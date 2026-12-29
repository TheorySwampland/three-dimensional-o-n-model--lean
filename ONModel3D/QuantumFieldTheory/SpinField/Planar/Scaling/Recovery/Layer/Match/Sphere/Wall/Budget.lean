module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two simultaneous wall costs in the full state. The angular
comparison still uses its local free reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall

open MeasureTheory StatisticalMechanics PhaseDiagram Critical Filter Scaling
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Trial.Relay
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial axial_pos)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : State} {α C K A B P R V a : ℝ} {l u : ℕ}

theorem origin_wall (r : Rates ν K A B) (g : Growth ν α C)
    (ht : Current.BoundedTwist) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ l u : ℕ, 1 ≤ l → threshold C K ≤ u →
    WallBound betaChi (Collar.localLaw 0 (u*l)) ν (box l) (box (u*l))
      (K * leg ν (u*l) / leg ν l) (P * cost ν l (u*l)) := by
  obtain ⟨M,hm,hd⟩ := Collar.local_domination ht
  have hK := zero_le_one.trans r.constant
  have hC := g.constant_pos
  have hM := zero_le_one.trans hm
  have hA := r.even.nonneg.1
  have hB := r.even.nonneg.2
  let P := price (M*(A*C^3)) (M*Collar.predictionFactor C B K (Collar.expansion C K)) C K
  have hp : 0 ≤ P := factor_nonneg (by positivity)
    (by unfold Collar.predictionFactor; positivity) hK
  refine ⟨P,hp,fun l u hl hw => ?_⟩
  obtain ⟨hs,hf⟩ := wide hl hw
  have hv := Nat.le_mul_of_pos_left l (Collar.expansion_pos g.constant r.constant)
  have hld : l ≤ u*l := by omega
  have hi : FreeReference ν (Collar.localLaw 0 (u*l)) (move 0 (box (u*l))) :=
    FreeReference.local_box g.free 0 (hl.trans hld)
  have h₂ := r.harmonic 0 l _ hl hld
  have ha := even_local g r.constant r.magnetic h₂ r.even hl hf hs
  have he := even_change hld hl (hd ν 0 _ (hl.trans hld)
    (FreeExterior.full g.free _)) hm ha
  have ho := (FreeReference.full g.free (move 0 (box (u*l)))).inside _ le_rfl
  simpa only [origin] using
    of_rates g hl hld hi ho hK hf (r.magnetic 0 l _ hl hld) h₂ he

theorem magnetic_size (g : Growth ν α C) (hl : 1 ≤ l) (hu : 1 ≤ u)
    {w : Site → ℝ} (hw : Profile ν l a V w) :
    Size (Collar.localLaw 0 (u*l)) ν (Match.magnetic (box l) w 0) (2*(C*V^2)) := by
  have h : move 0 (box l) ⊆ move 0 (box (128*(u*l))) :=
    cube_inside _ ((Nat.le_mul_of_pos_left _ hu).trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hm := size_shift (x := 0) (μ := Collar.localLaw 0 (u*l)) g.free
    (.finite h XY.aligned) (FreeExterior.full g.free _) (hw.variance_le g hl) 0
  have he (σ : Ω) : shift 0 σ = σ := by funext i; simp [shift]
  simpa only [he] using hm

def near (C K P : ℝ) := 12*P*C^2 + 2*K^2

def far (C V R P : ℝ) := 6*P*(4*(1+R^2*(2*(C*V^2))))*C^2

theorem budget (g : Growth ν α C) (hl : 1 ≤ l) (hu : 1 ≤ u)
    (hP : 0 ≤ P)
    (h : WallBound betaChi (Collar.localLaw 0 (u*l)) ν (box l) (box (u*l))
      (K * leg ν (u*l) / leg ν l) (P * cost ν l (u*l)))
    {w : Site → ℝ} (hw : Profile ν l a V w)
    {F : Fin 2 → Ω → ℝ} (hf : VectorTest (box l) F) (hB : ∀ σ, |F 0 σ| ≤ 1)
    (hp : 0 < response betaChi (box (u*l)) (Match.magnetic (box l) w))
    (hr : |ratio betaChi (box (u*l)) F (Match.magnetic (box l) w)| ≤ R) :
    let d := axial ν (u*l) / axial ν l
    let c := ratio betaChi (box (u*l)) F (Match.magnetic (box l) w)
    (∫ σ, wall betaChi (box (u*l)) (F 0) σ ^ 2 ∂ν.toMeasure) ≤ near C K P * d ∧
    (∫ σ, wall betaChi (box (u*l))
      (Match.residual F (Match.magnetic (box l) w) c 0) σ ^ 2 ∂ν.toMeasure) ≤
      far C V R P * (d / ((u:ℝ)^α)^2) := by
  intro d c
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hc := g.constant_pos
  have hs := Size.bounded (Collar.localLaw 0 (u*l)) ν hB
  have ht := magnetic_size g hl hu hw
  have hd : 0 ≤ d := (div_pos (axial_pos g.free _) (axial_pos g.free _)).le
  have hd' := cost_gain g hl (Nat.le_mul_of_pos_left _ hu)
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ hl'.ne',div_pow] at hd'
  have hv : 1 ≤ ((u:ℝ)^α)^2 :=
    one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast hu) g.pos.le)
  constructor
  · refine (h.near hf 0 hs).trans ?_
    have he := hd'.trans (mul_le_mul_of_nonneg_left (div_le_self (sq_nonneg _) hv) hd)
    rw [div_pow,mul_pow,leg_sq g.free,leg_sq g.free,near]
    unfold d
    rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left he hP]
  refine (h.far hf (VectorTest.magnetic _ _) hp.ne' 0 hs ht).trans ?_
  have hh : c^2 ≤ R^2 := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hr 2)
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd' hP) (by norm_num : (0:ℝ) ≤ 6))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh ht.nonneg))
      (by norm_num : (0:ℝ) ≤ 4)) (by positivity) (by positivity)).trans_eq ?_
  unfold far d
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall
end
