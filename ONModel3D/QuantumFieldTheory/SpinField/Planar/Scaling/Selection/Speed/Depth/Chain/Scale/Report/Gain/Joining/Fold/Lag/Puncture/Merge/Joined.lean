module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Dual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use the physical predictions twice, without changing the common outer test or the insertion. Accurate coupling at the detector pays both normalization errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge

open Critical Finset Filter Reference PowerSeries WordJet TreeJet
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s j m k P M : ℕ} {K : Channel (width m) A}
    {Y : Signal.Mark → ℕ × Finset Site} {p : List Signal.Mark} {S : Finset Site}
    {U : ℤ → Expansion ℕ A X} {x y : X} {mark : Fin 2 → A → ℝ}
    {τ ε B H E L ρ a : ℝ}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

open Relay.Layout (domain Placed)
open Survey (Index shell thickness)
open Recovery.Letter (Word)

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {g c N R : ℕ} {G G₀ α θ : ℝ}
    {hk : Meet.Mixing.Interior K} {hb : Baseline U s (-(j:ℤ))}
    {V : X → X → Word A (j^2) → Direction} {i : Survey.Index p} {v : Site}

local notation "Y₀" => shell m g (thickness 4 j)
local notation "S₀" => domain m (c*j)
local notation "e₀" => Density.Paired.demand B G P

theorem joined (hj : 6 ≤ j) (ha : 0 ≤ a) (haj : a ≤ j)
    (hH : 3 ≤ H) (hG : H ≤ G) (hG₀ : G₀ ≤ G)
    (hE : 0 ≤ E) (hB : 1 ≤ B) (he : θ ∈ Set.Ioc (0:ℝ) 1)
    (hP : Density.Paired.total B G + E + M + 1 ≤ P)
    (hpay : ∀ n ≤ p.length, exp (8*θ*j)*B^n*exp (θ*j) ≤ exp (E*a))
    (hw : Expense.Record K g j p) (hp : Placed m N (c*j) R (p.get i).1)
    (hR : R ≤ (p.get i).2.1) (hr : (g:ℝ)*R ≤ (p.get i).2.1)
    (ht : Survey.sites K Y₀ p ⊆ S₀)
    (hc : StatisticalMechanics.move ((p.get i).1+v) (box (j^2)) ⊆ S₀)
    (hplus : (p.get i).1 + Survey.axis (p.get i).2.1 ∈ S₀)
    (hminus : (p.get i).1 - Survey.axis (p.get i).2.1 ∈ S₀)
    (hz : (p.get i).1 ∈ S₀)
    (hin : Density.Paired.Input hk mark hb x c N k P θ B H G)
    (hs : Density.Still.Restored K Y₀ mark p hb x k
      (Density.Paired.budget m c) B θ e₀)
    (hmat : Matched hb K Y₀ mark p ht hc V x y i k τ P)
    (hclip : Axial.Clipped hb mark V x y i v k τ (exp (-(P:ℝ)*j)) ht hc hplus hminus)
    (ho : Outputs hb mark V x y k c N τ θ θ α G₀ e₀ hk (p.get i).1 v
      (p.get i).2.1 R (p.get i).2.2 hz hc hp) :
    let u := max ‖v‖ 1
    testNorm k 1 (near (Survey.panel K Y₀ mark p) U s j V x y (p.get i).1 (p.get i).2.1 i v)
      ≤ exp (E*a)*(u^3)⁻¹*(u/(p.get i).2.1)^α + exp (-(M:ℝ)*j) := by
  intro u
  obtain ⟨f,f',hf,hf',harea⟩ := ho
  have hmon := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hG₀ (Nat.cast_nonneg (α := ℝ) j))
  have hd := Density.Paired.dual hin hH hG hB he.1 he.2 hw hs i v hp hR ht hc hplus hminus
    (fun z hz => separate hw i hp hr z
      (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,Finset.mem_univ _⟩)) V y τ f f' (hf.mono (Set.Subset.refl _) hmon le_rfl)
    (hf'.mono (Set.Subset.refl _) hmon le_rfl)
  have hT : 0 ≤ Density.Paired.total B G := by
    unfold Density.Paired.total
    linarith only [hB,hH,hG]
  have htol : exp (-e₀*j) ≤ exp (-(P:ℝ)*j) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (by
      unfold Density.Paired.demand
      linarith only [hB,hH,hG])) (Nat.cast_nonneg _))
  have hu : 0 ≤ u := le_trans (norm_nonneg _) (le_max_left ..)
  have hu' := Real.rpow_nonneg (div_nonneg hu
    (Nat.cast_nonneg (α := ℝ) (p.get i).2.1)) α
  rw [mul_assoc]
  refine paired hj ha haj hT hE hB he.1.le hP
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg hu _)) hu') hpay hmat hclip hd ?_
  exact harea.trans (add_le_add (mul_assoc ..).le htol)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge
end
