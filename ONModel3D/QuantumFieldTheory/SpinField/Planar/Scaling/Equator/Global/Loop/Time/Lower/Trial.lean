module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Word.Rail.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Signed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From extended spatial cuts to real-valued schedules at every positive length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p M C : ℝ}
open Window.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path
open scoped ENNReal

universe w

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {t x : ℕ → ℝ} {U : Ultrafilter ℕ}
  {s h z A : ℝ} {e : ℝ → ℝ}

theorem ArmLimit.ordered (h : ArmLimit (entropy ν) t U x e)
    (hν : IsFreeBoundaryState betaChi ν) : OrderedArm (fun v => e v / v) := by
  have hs := Plane.strip hν
  have order (i : ℕ) := OrderedArm.of_concave (e := fun v => Tube.arm (entropy ν) v (t i+x i))
    (by simp [Tube.arm]) (Tube.arm_mono hs _) (Tube.arm_concave hs _)
  have hold (v : ℝ) (hv : 0 < v) := h hv (fun _ => v) tendsto_const_nhds
  refine ⟨fun v hv => div_nonneg (h.nonneg hν v hv) hv.le,?_,?_⟩
  · intro u hu v hv huv
    exact le_of_tendsto_of_tendsto ((hold v hv).div_const v) ((hold u hu).div_const u)
      (.of_forall fun i => (order i).secant hu hv huv)
  intro u hu v hv huv
  change u * (e u / u) ≤ v * (e v / v)
  rw [mul_div_cancel₀ _ (ne_of_gt hu),mul_div_cancel₀ _ (ne_of_gt hv)]
  exact le_of_tendsto_of_tendsto (hold u hu) (hold v hv)
    (.of_forall fun _ => Tube.arm_mono hs _ (le_of_lt hu) (le_of_lt hv) huv)

/-- A single set of physical cuts at a positive step. All straight
comparisons are made against the actual two-arm contact. -/
def Trial (Ω : H) (N : Net H) (α s z A h : ℝ) (hh : 0 < h) : Prop :=
  ∀ ε : ℝ, ∀ hε : ε ∈ Ioo (0:ℝ) (1/8),
    ∃ (G : ℝ → ℝ) (a : Rail.Ledger G) (ι : Type w) (c : Cut ι ℝ≥0∞)
      (d : Path → Path → ℝ≥0∞),
      (∀ j : ℤ, G (2*2^j) ≤ A * ((2*2^j)^α + (2*2^j)^(-α))) ∧
      a.Line z ∧ c.Realizes d ∧ c.Chain ∧ (∀ p q, d p q ≠ ⊤) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → (d (flats m) (flats n)).toReal ≤
        netContact Ω (planeNet N) (exp s) (4*h*m * exp s) (4*h*n * exp s)) ∧
      LocalSteps (net (fun p q => (d p q).toReal) (a.correction
        (Rail.speed hh hε.1 (Word.quarter hε))))

theorem Trial.raw (hν : IsFreeBoundaryState betaChi ν)
    (hc : Contact.Control (entropy ν) Ω N t U s)
    (hx : Tendsto x U (𝓝 s)) (he : ArmLimit (entropy ν) t U x e)
    {hh : 0 < h} (ht : Trial Ω N α s z A h hh) : Word.Raw α z e A h hh := by
  intro ε hε
  obtain ⟨G,a,ι,c,d,hg,hl,hr,ha,hf,hcut,hstep⟩ := ht ε hε
  let f := fun p q => (d p q).toReal
  let σ := Rail.speed hh hε.1 (Word.quarter hε)
  have hd : MergeLaw f := hr.mergeLaw_toReal ha hf
  have hext : ∀ u p q v : Path, f p q ≤ f (u ++ p) (q ++ v) :=
    fun _ _ _ _ => ENNReal.toReal_mono (hf _ _) (cut_extension hr ha _ _ _ _)
  have hcuts (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      f (flats m) (flats n) ≤ e (4*h*m) + e (4*h*n) - e (4*h*m + 4*h*n) :=
    (hcut m n hm hn).trans (hc x hx e he _ _ (by positivity) (by positivity))
  have hm := Word.motion hd hstep (a.correction_flat σ) hext hcuts hh
  refine ⟨f,a.correction σ,G,a,hd,hstep.full,
    Word.growth hh hε (he.ordered hν) hm (a.original σ),a.correction_flat σ,
    ?_,hext,a.original σ,hl,hg⟩
  intro m hm
  have h₁ := hcuts 1 m (by decide) hm
  rw [Nat.cast_one,mul_one,mul_right_comm 4 h (m:ℝ),
    show 4*h + 4*m*h = 4*((m:ℝ)+1)*h by ring] at h₁
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
