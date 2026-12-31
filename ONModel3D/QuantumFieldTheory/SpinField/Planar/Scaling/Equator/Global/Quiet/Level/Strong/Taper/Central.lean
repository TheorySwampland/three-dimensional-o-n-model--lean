module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Progress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The central aperture is priced at once. The transverse
coordinate places its two ends between the old and new observers,
uniformly as the opening is displaced. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


open Strong.Opening (inset)

def radius (p b : ℝ) := p-1000000*b

namespace Wide

variable (h : Wide p b)
include h

theorem position : radius p b ∈ Ico (0:ℝ) p := by
  unfold radius
  constructor <;> linarith only [h.room,h.pos]

theorem east (hz : z ∈ observer p t) :
    distance p z ≤ 0 ∧ 120*b < cut p b z := by
  have hd : z ∉ inset (distance p) 0 := by
    rw [initial h.size]
    rintro ⟨_,hi⟩
    rcases hz with hz|hz
    · exact hz (subset_closure hi.1)
    exact hz.1.1.2 (subset_closure hi)
  refine ⟨le_of_not_gt hd,?_⟩
  rcases hz with hz|hz
  · exact h.away hz
  exact h.far (outer_bound h.size hz.1.1)

theorem west (hz : z ∈ slab p 1 (-(radius p b)) (radius p b)) :
    distance p z ≤ 0 ∧ cut p b z < -(120*b) := by
  have hd : z ∉ inset (distance p) 0 := by
    rw [initial h.size]
    exact fun hi => hz.1.2 (subset_closure hi.1)
  refine ⟨le_of_not_gt hd,soften_upper h.pos (max_le ?_ ?_)⟩
  · have hx : |z.re| ≤ radius p b := by
      apply abs_le.mpr
      have h₁ := hz.2.1
      have h₂ := hz.2.2
      constructor <;> linarith only [h₁,h₂]
    unfold center
    unfold radius at hx
    linarith only [hx,h.pos]
  obtain ⟨_,hy⟩ := height_bound h.size hz.1
  have hu := mul_le_mul_of_nonneg_right (short h.size) h.size.1.le
  linarith only [hy,hu,h.pos,h.room,mul_nonneg h.size.1.le (abs_nonneg z.re)]

end Wide

theorem shown_nil (p a : ℝ) : shown p 1 a (-a) = Chord.cap p (-12) ∩ Chord.cap p 12 := by
  refine Subset.antisymm ?_ base_le
  rintro z ⟨hz,hi|hi⟩
  · exact ⟨hi,hz⟩
  exact (lt_irrefl _ (hi.1.trans hi.2)).elim

open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum Cyclic chargeAt join Apart)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {T d C : ℝ}

local notation "𝓜" => planeNet G.net


open Loop.Time
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt_self)

variable [TopologicalSpace.SeparableSpace H] {τ : ℕ → ℝ} {V : Filter Light.Index}

theorem central (q : Lower.Source G τ V) (hr : Corner.Rotations G ξ)
    (hx : Vacuum x) (g : Vacuum G.vacuum)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (he : Estimates x 𝓜 48 b 1) (hC : 0 ≤ C)
    (hh : Edge.Measures x 𝓜 1000000 b (1/100000) 2 C) (h : Wide p b) :
    score x 𝓜 p t 1 (radius p b) (radius p b) ≤ ENNReal.ofReal (3+2*C) := by
  let m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have ho : IsOpen (observer p t) := (family m hr h.size).open_reserve
  have ha := progress (t := t) (a := radius p b) m hr hx h.size abs_one
    (neg_le_self h.position.1)
  have hb := Strong.Opening.estimate_uniform (ι := Fin 2) (h.chart m hr)
    q hx g he hc zero_le_one ho (fun _ => h.east)
    (B := slab p 1 (-(radius p b)) (radius p b)) (fun _ => h.west)
    (fun _ hs => ⟨_,_,h.endpoints m hs,h.pair_fee hs hC hh⟩)
  refine ha.trans ?_
  rw [initial h.size,mul_one] at hb
  rw [ENNReal.ofReal_add (by norm_num) (by positivity)]
  simpa only [score,shown_nil,left,Hinge.given,chargeAt_self,zero_add] using hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
