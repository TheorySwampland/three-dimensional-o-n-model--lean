module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Invoice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Disk
import Mathlib.Tactic.Positivity

/-! At each selected visit, dilate the displacement inside the priced disk. A single power covers all truncation orders of the true inverse pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 1850000
set_option maxRecDepth 4096

open Filter Finset Asymptotics WordJet PowerSeries Critical Reference
open Meet (PositiveScale depth window)
open Meet.Weight (Room)
open TreeJet (Baseline Consistent Production late late_high)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Relay.Positive (Range divisor)
open Lag.Recenter (room room_positive included)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {mark : Fin 2 → A → ℝ}
    {m D : ℕ} {g : Filter ℕ} {w : ℕ → ℝ} {N : ℕ → ℕ} {δ : ℕ → X}

variable {σ : Type*} {f : Filter σ} {s j t n : σ → ℕ}
    {a : σ → ℝ} {x y : σ → X}

theorem Invoice.cost (h : Invoice g N m mark U)
    (ha : PositiveScale f a) (ht : Tendsto t f g) (hj : Tendsto j f atTop)
    (he : ∀ᶠ u in f, (j u:ℝ) ≤ ((D:ℝ)+1)*window a u)
    (hN : ∀ᶠ u in f, j u ≤ N (t u)) (hn : ∀ᶠ u in f, Range m (j u) (n u))
    (hx : x =O[f] a) :
    ∃ P, Cost f a (fun u => divisor mark U (t u) (-(j u:ℤ)) (x u) (n u)) P := by
  obtain ⟨M,hM,h⟩ := h
  have he' : ∀ᶠ u in f, (j u:ℝ) ≤ ((D+1:ℕ):ℝ)*window a u := by
    simpa only [Nat.cast_add,Nat.cast_one] using he
  obtain ⟨P,hP⟩ := budget ha he' hM
  refine ⟨P,fun k => IsBigO.of_norm_eventuallyLE ?_⟩
  obtain ⟨L,hL⟩ := Mark.late_rect (h k _ (allowance_pos D))
  filter_upwards [ht.eventually hL,hj.eventually_ge_atTop L,hN,he,hn,
    ha.window_top.eventually_ge_atTop 30,(room_positive ha).pos,included ha hx,hP]
    with u hl hj hN he hn hw hp hx hP
  rw [Real.norm_of_nonneg (apply_nonneg _ _)]
  let r := Arm.test (allowance D) k (j u) * room a u
  have hr : 0 < r := mul_pos (Real.exp_pos _) hp
  let z := r⁻¹ • x u
  have hz : ‖z‖ ≤ 1 := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le]
    exact (inv_mul_le_iff₀ hr).mpr (by rw [mul_one]; exact hx.trans (enlarged hw he))
  have hz' : x u = r • z := (smul_inv_smul₀ hr.ne' _).symm
  let p := Profile.test U (t u) (-(j u:ℤ)) (Lag.pairTest mark (n u))
  have hq : Arm.Graded (Lag.reciprocal p) :=
    Lag.reciprocal_graded (Profile.test_graded _ _ _ _)
  change testNorm k (room a u)⁻¹ (Lag.reciprocal p (x u)) ≤ _
  rw [hz',scale_norm hq,show r * (room a u)⁻¹ = Arm.test (allowance D) k (j u) by
    unfold r
    rw [mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]]
  exact (hl (j u) (mem_Icc.mpr ⟨hj,hN⟩) z hz _ hn).trans hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
