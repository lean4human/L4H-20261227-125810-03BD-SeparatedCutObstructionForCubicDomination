import Target
import Cut
open Finset

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n G deg D x y _ _ size hs
  obtain ⟨hx,hy,hxy,inside,outside,sep⟩ := hs
  refine ⟨?_,?_,?_⟩
  · have h := G.sum_degrees_eq_twice_card_edges
    have e (v : Fin n) : G.degree v = 3 := by
      change (G.neighborFinset v).card = 3
      have t : G.neighborFinset v = limitedNeighbors G univ v := by
        ext w
        simp [limitedNeighbors]
      rw [t,deg]
    simp only [e,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
    rw [card_sdiff_of_subset (subset_univ D),card_univ,Fintype.card_fin]
    omega
  · intro v hv
    have a := outside v (mem_sdiff.mp hv).2
    have b := Cut.split (deg v) D
    omega
  · rintro ⟨z,hz,good⟩
    have force (v : Fin n) (hv : v ∈ D) (he : v = x ∨ v = y) (hne : v ≠ z) :
        G.Adj v z := by
      have a := inside v hv
      rw [ite_eq_left he] at a
      have b := Cut.split (deg v) D
      have c := Cut.erase (G := G) (v := v) hz
      rw [good v (mem_erase.mpr ⟨hne,hv⟩)] at c
      by_contra h
      rw [ite_eq_right h] at c
      omega
    have iz : z = x ∨ z = y := by
      by_contra h
      exact sep z hz ⟨force x hx (.inl rfl) (fun e => h (.inl e.symm)),
        force y hy (.inr rfl) (fun e => h (.inr e.symm))⟩
    have sub : limitedNeighbors G D z ⊆ ({x,y} : Finset (Fin n)) := by
      intro v hv
      obtain ⟨hD,had⟩ := mem_filter.mp hv
      simp only [mem_insert,mem_singleton]
      by_contra h
      have a := inside v hD
      rw [ite_eq_right h] at a
      have b := Cut.split (deg v) D
      have c := Cut.erase (G := G) (v := v) hz
      rw [good v (mem_erase.mpr ⟨had.ne.symm,hD⟩),ite_eq_left had.symm] at c
      omega
    have a := inside z hz
    rw [ite_eq_left iz] at a
    have b := Cut.split (deg z) D
    have c := card_le_card sub
    rw [card_pair hxy] at c
    omega
