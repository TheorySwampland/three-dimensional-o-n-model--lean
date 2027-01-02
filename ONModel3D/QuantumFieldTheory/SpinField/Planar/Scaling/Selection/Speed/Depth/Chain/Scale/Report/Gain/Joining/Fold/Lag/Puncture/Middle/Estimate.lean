module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Upper
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose the word-length factor and the geometric depth before fixing any derivative order or clipping allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle

open Critical Filter Finset Network Reference TreeJet WordJet
open Network.Flow.Mark (Book)
open Survey (Index shell thickness)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k : ℕ} {S : Finset Site} {c : Site}
    {U : ℤ → Reference.Expansion ℕ A X} {K : Channel (width m) A}
    {p : List Signal.Mark} {mark : Fin 2 → A → ℝ}
local notation "Y₀" => shell m g (thickness 4 j)

open Meet (depth window)
open Magnetic.Word.Geometry (Ready)
open Relay.Positive (Range)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {κ : Type} [Fintype κ] {F : Flow.Frame κ} {b : Book κ}
    {l : Filter ℕ} {w P : ℕ → ℝ} {N : ℕ → ℕ} {q : ℕ → ℤ → Letters A}
    {α C J : ℝ} {hbase : ∀ s n, Baseline U s n}

def Estimate (l : Filter ℕ) (N : ℕ → ℕ) (U : ℤ → Reference.Expansion ℕ A X)
    (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (F : Flow.Frame κ) (b : Book κ) (P : ℕ → ℝ) (α : ℝ)
    (q : ℕ → ℤ → Letters A) (hbase : ∀ s n, Baseline U s n) (C J : ℝ) :=
  ∀ k L M : ℕ, 1 ≤ L → ∀ δ > (0:ℝ), ∀ H : ℝ,
    ∃ d : ℕ, ∀ᶠ s in l, ∀ t, F.size t ≤ P s →
    ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), d ≤ j →
    ∀ x y : X, ‖x‖ ≤ 1 → ∀ u, Ready α t j u →
    let p := Contact.marks b t j u
    let S := Relay.Layout.domain m (L*j)
    Homogeneous (q s (-(j:ℤ))) →
    ∀ V : X → X → (↥(box (j^2)) → A) → Direction,
    Potential.Posterior.Envelope (q s (-(j:ℤ))) k 144 (exp (1/2*j)) (V x y) →
    ∀ W ≥ (0:ℝ), ∀ σ > (0:ℝ), ∀ B : ℝ,
    (p.length:ℝ) ≤ B*W → 0 ≤ (J*B+σ)*W → (J*B+σ)*W ≤ j →
    (∀ i : Index p, Range m j (reduced σ W (p.get i)).2.1) →
    ∀ h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S, ∀ c : Site,
    ∀ hv : StatisticalMechanics.move c (box (j^2)) ⊆ S,
    (∀ i : Index p, (p.get i).2.1 * exp (-σ*W) ≤ ‖c-(p.get i).1‖) →
    ∀ r : ℕ, (∀ i : Index p, 4*(r:ℝ) ≤ ‖c-(p.get i).1‖) →
      Reading (hbase s (-(j:ℤ))) h mark hv V x y σ W (J*B+σ) δ H r k M

set_option maxHeartbeats 2500000 in
theorem Estimate.window
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (hw : Meet.PositiveScale l w) (hr : Meet.Weight.Room l w P N)
    (hm : F.period = (width m:ℝ)) (hb : b.unit.val ≤ 1) (hα : 0 < α)
    (hq : ∀ s n, Homogeneous (q s n))
    (hv : ∀ k : ℕ, ∀ᶠ z in late l N,
      ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      Potential.Posterior.Envelope (q z.1 (-(z.2:ℤ))) k 144
        (exp (1/2*z.2)) (V z.1 z.2 x y))
    (hC : 1 ≤ C) (hJ : 1 ≤ J) (hr' : Whitney.Mark.History K g F b α C)
    (h : Estimate l N U K g mark F b P α q hbase C J) :
    Window l w U V K g mark F b α hbase := by
  obtain ⟨L,hL,hl⟩ := Magnetic.Word.Geometry.length hα F
  intro B σ hσ
  let W₀ := L*B+1
  have h₀ : 1 ≤ W₀ := le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans hL)
    (Nat.cast_nonneg _))
  have hp : 1 ≤ J*W₀+σ :=
    (one_le_mul_of_one_le_of_one_le hJ h₀).trans (le_add_of_nonneg_right hσ.le)
  refine ⟨_,hp,?_⟩
  filter_upwards [Meet.Weight.valid hC hw B,ranges (K := K) (g := g) (ε := α)
    hw hm hb B hσ,eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (J*W₀+σ)] with D hd he hD ha k R M hR δ hδ H
  obtain ⟨d,h₁⟩ := h k R M hR δ hδ H
  obtain ⟨d',h₂⟩ := (TreeJet.later_iff (l := l) (T := N) (f := fun s j =>
    ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 → Potential.Posterior.Envelope
      (q s (-(j:ℤ))) k 144 (exp (1/2*j)) (V s j x y))).mp (hv k)
  have ht := Whitney.Read.depth_top hw hD
  filter_upwards [hd,he,hr.graphs B,hr.interior D,hw.large,h₁,h₂,
    ht.eventually_ge_atTop d,ht.eventually_ge_atTop d']
    with s hs hp' hg hi hw' h₁ h₂ hd₁ hd₂ j t hsize x y hx hy u hu p S
  have hW := zero_le_one.trans hw'
  have hn : (p.length:ℝ) ≤ W₀*Meet.window w s := by
    dsimp only [p]
    rw [Contact.marks_length]
    refine (hl t j u hu).trans ((mul_le_mul_of_nonneg_left hsize
      (zero_le_one.trans hL)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hW
  have hf := hp' t hsize u hu (hr' t j (hs _ hsize) u hu)
  exact h₁ t (hsize.trans hg) j (mem_Icc.mpr ⟨hs _ hsize,hi⟩) hd₁ x y hx u hu
    (hq s _) (V s j) (h₂ j (mem_Icc.mpr ⟨hd₂,hi⟩) x hx y hy)
    _ hW _ hσ _ hn (mul_nonneg (zero_le_one.trans hp) hW)
    ((mul_le_mul_of_nonneg_right ha hW).trans (Meet.lower_depth w D s)) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
