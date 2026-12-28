module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Rank.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Rank.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Rank.Endpoint

/-! A vector field tangent to the ideal of zero readings and
annihilating the prescribed observations yields a stationary
deformation. Formal isolation forces the velocity to vanish. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Rank

open PowerSeries Selection.Terminal Selection.Projection Selection.Geometric
open UniqueCFT.Rigidity.Approx (Conv)

variable {ι β α : Type} [Fintype ι] {F : ι → Formal ι} {v : β → Formal ι} {a : Arc ι}

omit [Fintype ι] in
theorem fixed_surface (ha : IsLocalHom a) (hi : Isolated F v a) (A : Surface ι)
    (hA : ∀ x, constantCoeff (A x) = a x) (hF : ∀ i, A (F i) = 0)
    (hv : ∀ j, A (v j) = C (a (v j))) (x : Formal ι) : A x = C (a x) := by
  obtain ⟨n,hn⟩ := hi
  have he (c : ℂ) : (diagonal n c).comp A = a := by
    refine hn _ (local_diagonal a ha A hA n c) (fun i => ?_) (fun j => ?_) (fun i => ?_)
    · rw [AlgHom.comp_apply,hF,map_zero]
    · rw [AlgHom.comp_apply,hv,diagonal_C]
    rw [AlgHom.comp_apply,← hA]
    exact (pow_dvd_pow _ (Nat.le_succ _)).trans (diagonal_close n c _)
  ext j k
  apply extract (N := n)
  intro c
  rw [diagonal_C,← AlgHom.comp_apply,he]

variable {T : Observation ι α}

theorem stationary_readings (hr : Reads F T.response) (ha : IsLocalHom a)
    (hf : ∀ i, a (F i) = 0) (i) : T.lift a (T.row i) = 0 := by
  ext n
  change coeff n (T.response a i) = coeff n 0
  rw [← hr a ha n (fun j m _ => by simp only [hf,map_zero]) i]
  simp only [hf,map_zero]

theorem zero_velocity (hr : Reads F T.response) (ht : Includes T)
    (ha : IsLocalHom a) (hf : ∀ i, a (F i) = 0) (hv : ∀ j, Conv (v j))
    (hc : ∀ j, Conv (a (v j))) (hi : Isolated F v a)
    (Y : α → Plane) (h0 : ∀ z, constantCoeff (Y z) = T.lift a z)
    (u : ι → α) (hd : ∀ z, derivative (Y z) = ∑ i, Y (T.shift z i) * Y (u i))
    (hz : ∀ z, Conv (T.lift a z) → derivative (Y z) = 0) (i : ι) : T.lift a (u i) = 0 := by
  have : CharZero Series := charZero_of_injective_ringHom (PowerSeries.C (R := ℂ)).injective
  obtain ⟨A,hA,hu⟩ := surface_velocity a ha (fun j => Y (u j))
  have he := series_unique hA h0 (fun z => by simp only [hu,hd])
  have hF (j) : A (F j) = 0 := by
    apply stationary_surface hr ha hA _ j
    intro k
    rw [he]
    have h := stationary_readings hr ha hf k
    apply derivative.ext
    · rw [hz _ (h.symm ▸ Conv.zero),map_zero]
    rw [h0,h,map_zero]
  have hx (j) : A (v j) = C (a (v j)) := by
    obtain ⟨z,hz'⟩ := ht _ (hv j)
    rw [← terminal_reading ha hA hz',he]
    apply derivative.ext
    · rw [hz _ ((hz' a ha).symm ▸ hc j),derivative_C]
    rw [h0,hz' a ha,constantCoeff_C]
  rw [← h0,← hu,fixed_surface ha hi A hA hF hx,derivative_C,map_zero]

variable [CommRing α] [Algebra ℂ α]

theorem trivial_kernel (H : ObservationAlgebra T) (hr : Reads F T.response) (ht : Includes T)
    (ha : IsLocalHom a) (hf : ∀ i, a (F i) = 0) (hv : ∀ j, Conv (v j))
    (hc : ∀ j, Conv (a (v j))) (hi : Isolated F v a)
    (u : ι → α) (hu : ∀ z, Conv (T.lift a z) →
      ∑ i, T.lift a (u i) * T.lift a (T.shift z i) = 0) (i : ι) :
    T.lift a (u i) = 0 := by
  obtain ⟨φ,hφ⟩ := lift_hom H a
  have hz (z) (h : Conv (T.lift a z)) : φ (transport H u z) = 0 := by
    rw [transport_apply,map_sum]
    simp only [map_mul]
    simp only [hφ]
    exact hu z h
  obtain ⟨Y,h0,hd,hy⟩ := flow φ (transport H u)
    (fun z h => hz z (by rw [← hφ,h]; exact Conv.zero))
  refine zero_velocity hr ht ha hf hv hc hi Y (fun z => (h0 z).trans (hφ z)) u ?_ ?_ i
  · intro z
    rw [hd,transport_apply,map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul,mul_comm]
  intro z h
  rw [hd]
  exact hy _ (hz z h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Rank
