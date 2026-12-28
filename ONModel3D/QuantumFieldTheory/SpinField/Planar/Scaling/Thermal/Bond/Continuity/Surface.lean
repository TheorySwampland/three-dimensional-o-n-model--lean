module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Continuity.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Annulus

/-! The thermal insertion as a function of the magnetic law and a
positive physical radius. Its value on the cluster set is independent
of the choice used in its definition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

/-- The zero extension is used only outside the intrinsic locus. -/
def insertionAt (ν : State) {S : LatticeFamily} (hS : IsRawField S) (f : RealTest)
    (r : Spacing) (Q : FieldLaw 2) : Magnetic Q := by
  classical
  exact if h : ∃ L : Line Q, Intrinsic ν hS f L then
    r.val ^ (-energy Q) • h.choose.sphere (4*r.val) else 0

def sampleAt (ν : State) (r a : Spacing) : Vector ν :=
  (Unit.p ν (meshRadius a))⁻¹ • P ν (r.val * meshRadius a) 0

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {L : Line Q} {u : ℕ → ℕ} {hup : ∀ i, 0 < u i}
    {a t : ℕ → Spacing} {r : Spacing}

theorem Intrinsic.insertionAt_eq (h : Intrinsic ν hS f L) (hu : Tendsto u atTop atTop)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q) (r : Spacing) :
    insertionAt ν hS f r Q = r.val ^ (-energy Q) • L.sphere (4*r.val) := by
  have he : ∃ M : Line Q, Intrinsic ν hS f M := ⟨_,h⟩
  have hr : 0 < r.val := r.property
  rw [insertionAt,dite_eq_left he,he.choose_spec.unique h hu hc (by positivity : 0 < 4*r.val)]

variable (h : AnnularSource ν hS f) (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
include h hν hf

theorem AnnularSource.wall (hu : Tendsto u atTop atTop)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q)
    {v : ℕ → ℝ} (hv : Tendsto (fun i => v i / u i) atTop (𝓝 r.val)) :
    Strong hS f hup (fun i => (Unit.p ν (u i))⁻¹ • P ν (v i) 0) (insertionAt ν hS f r Q) := by
  have ha : Vanishing (fun i => reciprocal (u i) (hup i)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hu)
  obtain ⟨L,Δ,e,hd,he,hi,_⟩ := h.intrinsic hν hf ⟨_,ha,hc.1⟩
  rw [hi.insertionAt_eq hu hc,hd.energy_eq]
  exact (hi _ _ hu hc).insertion hν hu hc.1 he r.property hv

theorem AnnularSource.sample_limit (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (a i)) atTop (𝓝 Q))
    (ht : Tendsto t atTop (𝓝 r)) :
    Strong hS f (u := fun i => meshRadius (a i)) (fun i => meshRadius_pos (a i))
      (fun i => sampleAt ν (t i) (a i)) (insertionAt ν hS f r Q) := by
  refine h.wall hν hf (meshRadius_tendsto ha) (rounded_limit hν hS hf ha hl)
    (v := fun i => (t i).val * meshRadius (a i)) ?_
  exact (tendsto_subtype_rng.mp ht).congr fun i =>
    (mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (meshRadius_pos (a i))).ne').symm

theorem AnnularSource.norm_insertionAt (hQ : Q ∈ clusterLaws ν S f) (r : Spacing) :
    ‖insertionAt ν hS f r Q‖ = r.val ^ (-energy Q) := by
  obtain ⟨L,_,_,_,_,hi,_⟩ := h.intrinsic hν hf hQ
  obtain ⟨a,ha,hl⟩ := hQ
  have hr : 0 < r.val := r.property
  rw [hi.insertionAt_eq (meshRadius_tendsto ha) (rounded_limit hν hS hf ha hl),
    norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hr _),L.unit (by positivity),mul_one]

theorem AnnularSource.inner_insertionAt (hQ : Q ∈ clusterLaws ν S f) (r s : Spacing)
    (hrs : r ≤ s) : ⟪insertionAt ν hS f r Q,insertionAt ν hS f s Q⟫_ℝ =
      ‖insertionAt ν hS f s Q‖ ^ 2 := by
  obtain ⟨a,ha,hl⟩ := hQ
  have hc := (rounded_limit hν hS hf ha hl).1
  have hr := h.sample_limit hν hf ha hl (tendsto_const_nhds (x := r))
  have hs := h.sample_limit hν hf ha hl (tendsto_const_nhds (x := s))
  rw [← real_inner_self_eq_norm_sq]
  refine tendsto_nhds_unique_of_eventuallyEq (hr.inner hc hs) (hs.inner hc hs) ?_
  filter_upwards with i
  simp only [sampleAt,real_inner_smul_left,real_inner_smul_right]
  rw [inner_nested hν (mul_le_mul_of_nonneg_right (show r.val ≤ s.val from hrs)
    (Nat.cast_nonneg (meshRadius (a i)))),inner_nested hν le_rfl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
