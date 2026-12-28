import Target
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto
open Finset
namespace Cut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)} {v z : Fin n}
lemma split (h : (limitedNeighbors G univ v).card = 3) (D : Finset (Fin n)) :
    (limitedNeighbors G D v).card + (limitedNeighbors G (univ \ D) v).card = 3 := by
  classical
  rw [← h, ← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [limitedNeighbors,mem_filter,mem_union,mem_sdiff,mem_univ]
    tauto
  · rw [disjoint_left]
    simp only [limitedNeighbors,mem_filter,mem_sdiff,mem_univ]
    tauto

lemma erase [DecidableRel G.Adj] (hz : z ∈ D) :
    (limitedNeighbors G (D.erase z) v).card + (if G.Adj v z then 1 else 0) =
      (limitedNeighbors G D v).card := by
  classical
  have e : limitedNeighbors G (D.erase z) v = (limitedNeighbors G D v).erase z := by
    ext i
    simp [limitedNeighbors,and_assoc]
  rw [e]
  by_cases h : G.Adj v z
  · rw [ite_eq_left h,card_erase_add_one]
    simp [limitedNeighbors,hz,h]
  · rw [ite_eq_right h,add_zero,erase_eq_of_notMem]
    simp [limitedNeighbors,h]
end Cut
