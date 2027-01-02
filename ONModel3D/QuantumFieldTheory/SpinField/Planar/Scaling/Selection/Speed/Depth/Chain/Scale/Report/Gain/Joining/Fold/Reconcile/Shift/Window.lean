module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Available
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inputs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The signed reference, the movement estimate, and the two geometric apertures have a common late window for every ready template. No sensor is selected after the direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift

open Filter Real Critical NonGaussian Reference Recovery.Letter WordJet Network
open TreeJet (Baseline Consistent table late late_high Production)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Network.Flow.Mark (Book)
open Meet.Mixing (mean)
open Relay.Positive (inner Priced)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {ψ : RealTest} {e : Tag.Gain} {ξ τ ζ α C : ℝ}
    {m : ℕ} {l : Filter ℕ} {T : ℕ → ℕ}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)}

local notation "lab" => fun i (u : A × Tag.Bits) => ζ * Tag.mark i u

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ}
    {g n B : ℕ} {R ρ : Spacing} {ε : ℝ}

private theorem whole {p : ℕ × ℕ → Prop} (h : ∀ᶠ z in late l T, p z) :
    ∃ d, ∀ᶠ s in l, ∀ j ∈ Finset.Icc d (T s), p (s,j) :=
  (TreeJet.later_iff (f := fun s j => p (s,j))).mp h

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4500 in
theorem estimate (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ τ)
    (hζ : 0 < ζ) (hc : Meet.Mixing.Interior K) (ha : Growth ν α C)
    (hu : Exchange.Inputs l T K β q U) (hmark : Expense.Marked β lab)
    (hr : TreeJet.Adjust.Geometry F b m g n B R ρ ε)
    (hs : ∀ L₀ : ℕ, ∀ᶠ z : ℕ × ℕ in late l T, ∃ L ≥ L₀,
      ∃ V : Sensor (A × Tag.Bits) 0 L, ∃ W : Sensor (A × Tag.Bits) 0 (combine m L),
        W = (Recovery.Layer.Band.Tree.one V m (Meet.Terminal.rule hc)).output ∧
        Exchange.Reads ν ψ e ξ τ β V (q z.1 (-(z.2:ℤ))) ∧
        Exchange.Reads ν ψ e ξ τ β W (q z.1 (-(z.2:ℤ)+1)))
    (k P : ℕ) : Large l T U m lab F b ε k P := by
  have hm := Nat.one_lt_cast.mp (F.period_gt.trans_eq hr.width_eq)
  have hw := Nat.cast_pos (α := ℝ) |>.mpr (show 0 < width m from zero_lt_one.trans hm)
  let r : Spacing := ⟨min ρ.val (width m:ℝ)⁻¹,lt_min ρ.property (inv_pos.mpr hw)⟩
  have hρ : (width m:ℝ)*r.val ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right ..) hw.le).trans_eq (mul_inv_cancel₀ hw.ne')
  have he : 2*r.val ≤ ε := (mul_le_mul_of_nonneg_left (min_le_left ..) zero_le_two).trans hr.spread
  obtain ⟨L₀,_,n₀,p,_,_,hp⟩ := available (q := q) (U := U) hν hf hζ hm hc ha hu.production
    hu.internal hu.respects hmark hu.baseline hu.consistent hu.base hu.forward hu.shifted k P (inner r)
    (fun _ _ => 0) (fun _ _ => 1) (fun _ _ _ _ => zero_lt_one)
  obtain ⟨D,hD,hd⟩ := margins hr.width_eq (by linarith only [hr.protect]) hr.short hρ he n₀
  obtain ⟨d,h⟩ := whole ((hs L₀).and (hp.and (mobile hu.shifted m P p)))
  refine ⟨D,hD,p.decay/4,div_pos p.decay_pos (by norm_num),d,?_⟩
  filter_upwards [h] with s hy t j hj hj₀ x hx u hrdy w hlen v z hv hspace S V h₀ h₁
  obtain ⟨⟨L,hL,V₀,W₀,hW,hf',hc'⟩,hp',hm'⟩ := hy j (Finset.mem_Icc.mpr ⟨hj₀,(Finset.mem_Icc.mp hj).2⟩)
  exact (hp' L hL hW hf' hc' x hx).estimate (hu.consistent _ _) (hm' x hx) hrdy
    (hd t j (Finset.mem_Icc.mp hj).1 u hrdy) hlen hv hspace h₀ h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift
end
