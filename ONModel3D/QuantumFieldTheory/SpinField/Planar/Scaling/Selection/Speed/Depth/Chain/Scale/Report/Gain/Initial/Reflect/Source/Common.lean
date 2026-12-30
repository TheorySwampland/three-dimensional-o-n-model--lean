module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Source.Price
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A common signed statistic with a small first moment and the two actual likelihood comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Source

open Filter MeasureTheory Reference Carrier Readout Stage
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Real (log exp sqrt)
open Trace (close_to_zero log_large)
open Shape (Physics Request Stock allowance cutoff extra)
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {B J m ℓ r n R a b : ℕ} {C c d y u ε : ℝ} {p q : Letters A}
    {f g : ∀ t, Word A t → ℝ} {P : Physics} {s : Request P B y u ε} {r₀ : ℕ}
    {β : Group3 →* Equiv.Perm A} {t t' : Meter} {x : Layer A}

open Carrier.Feedback (summed Modulo)
open Meet.Reading (record)
open Carrier.Spin (carryWord)

/-- The comparison data used at a single translate of the two chains. -/
def Known (β : Group3 →* Equiv.Perm A) (p q : Letters A)
    (f g : ∀ r, Word A r → ℝ) (b : ℕ) (c C d : ℝ) : Prop :=
  let v := Carrier.Relative.variation p q (Tier.average β f) (Tier.average β g)
  ∃ w : ∀ r, Word A r → ℝ,
    Decays q 2 c (d^(-(b:ℝ))) v ∧ Decays q 2 c (d^(-(b:ℝ))) w ∧
    (∀ h : Homogeneous q, Modulo h 1 27 c (d^(-(b:ℝ))) v w) ∧ ‖summed q w‖ ≤ C*d

/-- A single statistic for every admissible pair of inner and outer radii. -/
structure Common (β : Group3 →* Equiv.Perm A) (p q : Letters A) (m B : ℕ) (d : ℝ) where
  T : Word A m → ℝ
  fixed : ∀ a z, T (carryWord β a m z) = T z
  rare : Rare p p q T (cutoff B d) d
  rare' : Rare q p q T (cutoff B d) d
  signed : ∀ r n R : ℕ, r+2*m+2*trunc d ≤ n → n+m ≤ R → R ≤ 8*Shape.radius d →
    ∀ D : ℝ, 1 ≤ D → D ≤ 4 → ∃ η E : ℝ,
      Signed p q m r n R D (cutoff B d) (signedSum T n) η E ∧ η ≤ d ∧ 6*E ≤ d^(allowance B)

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem mean (w : Lp ℝ 2 q.toMeasure) : (∫ z, |w z| ∂q.toMeasure) ≤ ‖w‖ := by
  simp only [← Real.norm_eq_abs]
  rw [← lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable w),← toReal_eLpNorm,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp w).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

theorem common (A : Type) [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (t t' : Meter) (hB : 1 ≤ B) (a b : ℕ) (hc : 0 < c) (hC : 1 ≤ C) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ {β : Group3 →* Equiv.Perm A} {x : Layer A}
      {f g : ∀ r, Word A r → ℝ} {v : Parameters},
      Input v β x → t.offers x.p f → t'.offers x.q g → distance 2 a x.p x.q ≤ d →
      Known β x.p x.q f g b c C d → Nonempty (Common β x.p x.q (localSize t t' d) B d) := by
  obtain ⟨M,hM,J,hm⟩ := (Trace.Poly.const zero_le_one).add (local_poly t t')
  obtain ⟨δ,hδ,hs⟩ := Clump.signed_site (A := A) a J (by linarith : 0 ≤ C+55)
    (zero_le_one.trans hM)
  filter_upwards [close_to_zero one_pos,close_to_zero hδ,prices t t' hB,
    potential_tail hc b,hm] with d hd hδ' hp he hsize β x f g v hi ht ht' hdist hw
  obtain ⟨w,hv,_,hmod,hw⟩ := hw
  obtain ⟨h₁,h₂,h₃⟩ := local_size t t' hp.positive
  obtain ⟨T,hT,hcheck,hstat⟩ := statistic hi.sym hi.sym' hi.hp hi.hq hi.pos hi.pos' h₁
    (by decide : 1 ≤ 1) hc hv (hmod hi.hq) ((mean (q := x.q) (summed x.q w)).trans hw)
  have hsmall : (∑ z ∈ Finset.univ.filter (Clump.checked x.p x.q (localSize t t' d)),
      entries x.q (box (localSize t t' d)) z * |T z|) ≤ (C+55)*d := by
    refine hcheck.trans ?_
    rw [show 1 + 2*((27:ℕ):ℝ) = 55 by norm_num]
    linarith only [he]
  have hrare := hs hd.1 hδ'.2.le hi.hp hi.hq hp.cap hdist hsize.2 T hsmall
  refine ⟨⟨T,hT,fun i => (hrare i).1,fun i => (hrare i).2,?_⟩⟩
  intro r n R hr hn hR D hD hD'
  have hleft := ht _ _ _ _ _ hp.first h₂ hr hn
  have hright := ht' _ _ _ _ _ hp.second h₃ hr hn
  have hgeom : r+3*trunc d+1 ≤ n := by omega
  exact ⟨_,_,hstat hgeom hn hD (Shape.cutoff_nonneg hd.1 hd.2.le) hleft hright,
    hp.small R hR D hD hD'⟩

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
