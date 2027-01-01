module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Scope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer the finite affine variation of any narrow positive test to the original unregularized derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable (h : Ready F S w M a q p D l m e A E X K C α β n)
    (u : Range 1 ρ L c x m) (s : Shape 1 ρ L c ω)

namespace Ready
include h

variable {γ ζ : ℝ}
include u s

theorem gain (hv : Bridge S n α γ ζ) (hg : Test 1 x g)
    (hn : 0 ≤ g) (hb : Test.Narrow g) (hj : Suitable F 1 c J) (i : Fin 3)
    (hR : (high K C ρ L c x)^(-(4:ℝ)) ≤ R)
    (hr : ∀ t ∈ Icc (0:ℝ) 1,
      |reading F w a (affine (profile F w ω) g t) ω J i -
        reading F w a (profile F w ω) ω J i| ≤ R) :
    |derivative F w a (profile F w ω) ω J i g| ≤ ζ*R*(high K C ρ L c x)^γ := by
  let U := high K C ρ L c x
  let H := h.large_scope u s hg hn
  have ht := h.remote _ _ _ _ u ω g s hg hn J
    (fun z => hj.elim (fun h => h.bound z) (fun h => (h z).trans (min_le_left ..))) i
  have hh := h.shifted u s hg hn hb
  have hu := H.resources.base
  have hx := zero_lt_one.trans_le H.resources.inner.one
  have he := Trial.control h.packet (zero_le_one.trans H.amp) H.pos H.resources
    h.degree h.rate H.exchange H.data H.length hh hj ht
  have hm := (hh U le_rfl).mass.mono
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))

  have hw := Trial.source_zero H.data
  refine hv h.cap h.bounded hw.toCompactSource hg.compact hu
    (by positivity) (allowance hu n) hR hm he ?_
  intro t h₀
  exact hr (t/2) ⟨div_nonneg h₀.1 zero_le_two,by linarith only [h₀.2]⟩

end Ready
end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
