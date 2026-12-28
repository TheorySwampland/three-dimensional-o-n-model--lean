module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Calibration

/-! An enlarged free comparison cube around every fine cell fits
inside one fixed multiple of the coarse box. The angular hypotheses
are imposed only on the common free reference graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open MeasureTheory StatisticalMechanics LayerBridge.Surface
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
open Scaling.Equator.Window.Prediction (gap gap_le move_inside surround)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Collar (localLaw Dominates Estimates expansion expansion_pos predictionFactor)
open NonGaussian (betaChi)
local notation "Ω" => SpinConfiguration 2

structure Rates (ν : State) (K A B : ℝ) : Prop where
  constant : 1 ≤ K
  magnetic : ∀ o l d, 1 ≤ l → l ≤ d → FirstRate ν o l d K
  harmonic : ∀ o l d, 1 ≤ l → l ≤ d → SecondRate ν o l d K
  even : Estimates ν 2 A B

def threshold (C K : ℝ) := max (128*(expansion C K + 1)) ⌈16*K^2*C⌉₊

variable {ν π : State} {x i o : Site} {l m u N : ℕ} {M T A B α C K : ℝ}

theorem cover (o : Site) (hl : 1 ≤ l) (hi : i ∈ box m)
    (hN : 128 ≤ N) (hu : u ≤ width m/N) :
    move (center o l i) (box (128*(u*l))) ⊆ move o (box (3*width m*l)) := by
  have hb : 128*u ≤ width m := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left u hN).trans ((Nat.le_div_iff_mul_le (by omega : 0 < N)).mp hu)
  have hc : gap o (center o l i) ≤ width l * m := by
    have h₁ := center_gap o l 0 i
    rw [show center o l 0 = o by simp [center]] at h₁
    rw [h₁]
    exact Nat.mul_le_mul_left _ (gap_le.mpr (by rw [origin]; exact hi))
  apply move_inside
  refine (Nat.add_le_add hc (show 128*(u*l) ≤ width m*l by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hb)).trans ?_
  unfold width
  nlinarith

theorem wide (hl : 1 ≤ l) (hu : threshold C K ≤ u) :
    128 * (expansion C K * l + 1) ≤ u*l ∧ 16*K^2*C ≤ ((u*l:ℕ):ℝ)/l := by
  have he := (le_max_left _ _).trans hu
  have hh := (le_max_right _ _).trans hu
  have h₁ := Nat.mul_le_mul_right l he
  change 128*(expansion C K+1)*l ≤ _ at h₁
  rw [mul_assoc,add_mul,one_mul] at h₁
  have hp : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ hp.ne']
  exact ⟨(Nat.mul_le_mul_left 128 (Nat.add_le_add_left hl _)).trans h₁,
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hh)⟩

theorem Rates.graph (r : Rates ν K A B) (a : Growth ν α C)
    (hl : 1 ≤ l) (hu : threshold C K ≤ u) (hm : 1 ≤ M)
    (hπ : FreeExterior π (move x (box (128*(u*l)))))
    (hd : Dominates π (localLaw x (u*l)) (move x (box (32*(u*l)))) M)
    {F : Fin 2 → Ω → ℝ} (hf : ∀ j, Size (localLaw x (u*l)) π (F j) T) :
    Graph ν π x l (u*l) K (M*(A*C^3)) (M*predictionFactor C B K (expansion C K)) F T := by
  obtain ⟨h,hs⟩ := wide hl hu
  have hv := Nat.le_mul_of_pos_left l (expansion_pos a.constant r.constant)
  have hld : l ≤ u*l := by omega
  have hi : FreeReference ν (localLaw x (u*l)) (move x (box (u*l))) :=
    FreeReference.local_box a.free _ (hl.trans hld)
  have ho := hπ.region ((surround x (u*l)).trans (cube_inside x (by omega)))
  have hh := r.harmonic x l _ hl hld
  exact ⟨ho _ le_rfl,r.magnetic x l _ hl hld,hh,_,hi,
    even_change hld hl hd hm (even_local a r.constant r.magnetic hh r.even hl hs h),hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
