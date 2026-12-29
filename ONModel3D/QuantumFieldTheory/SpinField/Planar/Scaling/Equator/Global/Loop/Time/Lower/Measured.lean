module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.EnlargedRecovery
import Mathlib.Tactic.Positivity

/-! One measured physical source suffices for all moving lengths, translations and dyadic steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Set Real Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open NonGaussian (betaChi)
open scoped ENNReal

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {t : ℕ → ℝ} {V : Filter Light.Index} {U : Ultrafilter ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

open Plane (entropy)
open scoped Topology
open UniqueCFT.Selection UniqueCFT.Selection.Loop

variable {α p M Z : ℝ}

theorem Source.schedules [TopologicalSpace.SeparableSpace H] [V.NeBot] (q : Source G t V)
    (hν : IsFreeBoundaryState betaChi ν) (ha : α ∈ Ioo (0:ℝ) (1/64))
    (hU : (U : Filter ℕ) ≤ atTop) (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U)
    (hZ : 0 ≤ Z) (hb : ∀ s, ProbePrice (Scale.ground G s) Z) :
    ∀ᵐ s, ∀ z : ℝ, StripLimit (entropy ν) t U s z →
      ∀ x : ℕ → ℝ, Tendsto x U (𝓝 s) →
      ∀ e : ℝ → ℝ, ArmLimit (entropy ν) t U x e →
        Schedules α (1/128) z e (196608*(Pressure.Budget.weight * Z) * exp (α*|s|)) := by
  have hc := Contact.finite_control_of_pairs hν hU hV ht q.unit q.planar q.pairs q.enlarged
  filter_upwards [hc,Scale.radii q.outer] with s hs hgood
  have hf := hs.2 (Scale.straight q.unit q.planar q.rigid (q.circles _ (exp_pos s)))
  have hw := Scale.Source.windows q hν ht hV s
  intro z hz x hx e he n h hh
  have hpos : 0 < h := by unfold h; positivity
  have htrial : Trial.{u,u} G.vacuum G.net α s z
      (Pressure.Budget.weight * Z * exp (α*|s|)) h hpos := by
    apply Scale.trial hpos hf
    exact fun _ _ => hw.step (q.rail s) hν ht hV hz ha.1 (q.pairs.shift s)
      (q.enlarged.shift s) hZ (hb s) hf (hgood n) _
  have hprice := Pressure.Budget.weight_pos
  rw [mul_assoc 196608]
  exact Word.step_of_raw ha ⟨hpos,hh⟩ (by positivity) (htrial.raw hν hs.1 hx he)

/-- A physical source along a subsequence, using a single refinement
of the volume and digit limits. No moving-radius information is assumed. -/
def Sampled (t : ℕ → ℝ) : Prop :=
  ∃ (τ : ℕ → ℕ) (U : Ultrafilter ℕ) (V : Filter Light.Index) (H : Type u)
    (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (_ : TopologicalSpace.SeparableSpace H) (G : Ground H),
      (U : Filter ℕ) ≤ atTop ∧ Tendsto (t ∘ τ) U atTop ∧ V ≤ Light.mesh U ∧
      V.NeBot ∧ Nonempty (Source G (t ∘ τ) V)

theorem late_of_source (hν : IsFreeBoundaryState betaChi ν) (ha : α ∈ Ioo (0:ℝ) (1/64))
    (hs : ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      (∀ i, smooth α (Solo.signal (entropy ν) (Solo.q p 1)) (t i) ≤ M) → Sampled.{u} t) :
    Late (entropy ν) α p M := by
  obtain ⟨Z,hZ,hb⟩ := common_price.{u} hν
  have hw := Pressure.Budget.weight_pos
  apply of_schedules hν ha (show (0:ℝ) < 1/128 by norm_num)
    (show 0 ≤ 196608*(Pressure.Budget.weight * Z) by positivity)
  intro t ht hm
  obtain ⟨τ,U,V,H,h₁,h₂,h₃,h₄,G,hU,ht',hV,hnb,⟨q⟩⟩ := hs t ht hm
  exact ⟨τ,U,q.schedules hν ha hU ht' hV hZ (hb q ht' hV)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
