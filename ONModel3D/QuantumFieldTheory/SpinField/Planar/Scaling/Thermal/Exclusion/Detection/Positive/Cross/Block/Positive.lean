module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Part
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Adjoint

/-! Each charge projection itself preserves positivity. The negative
part of a projected positive vector is dominated by the complement
and therefore has zero pairing with the charge ground state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open Selection.Threshold (Fiber)
open Mixing (Projection PositivePlane Order)
open Wall (vacuum)

variable {ι : Type*} {l : Filter ι} {P : Fiber} {χ : P.Charge}
  {A : Frame P l} {V W : ι → Space} {x y : P.E} {B : ℝ}

theorem sub_near (hv : Tendsto (fun i => dist (V i) (A.lift i x)) l (𝓝 0))
    (hw : Tendsto (fun i => dist (W i) (A.lift i y)) l (𝓝 0)) :
    Tendsto (fun i => dist (V i - W i) (A.lift i (x-y))) l (𝓝 0) := by
  have ht := hv.add hw
  rw [zero_add] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  rw [map_sub,dist_eq_norm,dist_eq_norm,dist_eq_norm,sub_sub_sub_comm]
  exact norm_sub_le ..

theorem dominated [l.NeBot] (ha : PositivePlane A) (ho : Order P χ)
    (hv : Tendsto (fun i => dist (V i) (A.lift i x)) l (𝓝 0))
    (hv' : ∀ᶠ i in l, 0 ≤ᵐ[vacuum] ⇑(V i))
    (hw' : ∀ᶠ i in l, 0 ≤ᵐ[vacuum] ⇑(W i))
    (hp : Projection A (fun i => Lp.posPart (V i-W i)) y)
    (hb : ∀ᶠ i in l, ‖V i-W i‖ ≤ B) : x-y ∈ P.positive := by
  apply Disk.Cone.positive ha ho (project_sub (project_wave hv) hp) (B := ‖x‖+1+B)
  · filter_upwards [(norm_limit hv).eventually_le_const (lt_add_one _),hb] with i hi hj
    exact (norm_sub_le ..).trans (add_le_add hi ((pos_bound _).trans hj))
  · filter_upwards [hv',hw'] with i hi hj
    filter_upwards [hi,hj,Lp.coeFn_sub (V i) (W i),Lp.coeFn_posPart (V i-W i),
      Lp.coeFn_sub (V i) (Lp.posPart (V i-W i))] with σ h₁ h₂ h₃ h₄ h₅
    rw [h₅,Pi.sub_apply,h₄,h₃,Pi.sub_apply]
    exact sub_nonneg.mpr (max_le (sub_le_self _ h₂) h₁)

variable {u : Ultrafilter ι} {C : Frame P (u : Filter ι)} [CompleteSpace P.E]

theorem positive (hc : PositivePlane C) (ho : Order P χ) (hx : x ∈ P.positive) :
    P.project χ x ∈ P.positive := by
  obtain ⟨V,hv,hv'⟩ := hc _ (ho.complement x hx)
  obtain ⟨W,hw,hw'⟩ := hc _ hx
  have ht := sub_near hv' hw'
  rw [sub_right_comm,sub_self,zero_sub] at ht
  have hb := (norm_limit ht).eventually_le_const (lt_add_one _)
  obtain ⟨y,_,hp⟩ := Mixing.project C (V := fun i => Lp.posPart (V i-W i))
    (by positivity : 0 ≤ ‖-P.project χ x‖+1) (hb.mono fun _ hi => (pos_bound _).trans hi)
  obtain ⟨hy,hz,he⟩ := pos_ortho hc ho ht hb hp
  have hd := dominated hc ho hv' hv hw hp hb
  have hi := (ho.dual _).mp hd _ (P.pos χ)
  rw [inner_sub_left,inner_sub_left,P.pairing,sub_self,zero_sub,neg_nonneg] at hi
  have hu := vanishes hy (le_antisymm hi ((ho.dual _).mp hy _ (P.pos χ)))
  rw [sub_neg_eq_add,inner_add_right,← symmetric ho,hu,inner_zero_left,add_zero] at he
  rwa [inner_self_eq_zero.mp he,zero_sub,neg_neg] at hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block
end
