module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Trim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two independent bands with arbitrary extra conditioning
inside either one. Reflect once to select the negative hemisphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Loop.Time
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Thin (Advance)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : H} {V U : Motion H} {A B : Set ℂ}
    {τ : ℕ → ℝ} {ℱ : Filter Light.Index}

local notation "𝓜" => planeNet G.net

open Corner.Thin (Changes slit)
open UniqueCFT.Entropy.Notch (opening)
open UniqueCFT.Geometry.Pulse (rectangle)
open scoped ComplexConjugate

variable {l δ C b d : ℝ} {P Q Z : Set ℂ} {ξ : ℝ → H} {T : ℝ}

theorem Cover.central {f : Profile} (hf : Cover c a r h f) (ht : Tight c (a+r)) :
    opening f ⊆ rectangle (-4) 4 h := by
  intro z hz
  have hi := hf.inside hz
  have hh := ht.contains hi.1
  exact ⟨⟨by linarith only [hh.1],by linarith only [hh.2]⟩,hi.2⟩

theorem reflect_changes (h₀ : Changes (below 0) (slit c a h) (slit d b h) P Q Z) :
    Changes (above 0) (slit c a h) (slit d b h) (conj ⁻¹' P) (conj ⁻¹' Q) (conj ⁻¹' Z) := by
  have he (c a : ℝ) (z : ℂ) : conj z ∈ slit c a h ↔ z ∈ slit c a h := by simp [slit]
  have ht (z : ℂ) : conj z ∈ below 0 ↔ z ∈ above 0 := by
    change (conj z).im < 0 ↔ 0 < z.im
    simp
  refine ⟨h₀.first.preimage Complex.continuous_conj,h₀.second.preimage Complex.continuous_conj,
    h₀.test.preimage Complex.continuous_conj,preimage_mono h₀.mono,h₀.apart.preimage _,?_,?_,?_,?_⟩
  · intro z hz
    exact (h₀.fixed (a := conj z) ⟨(ht z).mpr hz.1,hz.2⟩).imp
      (he _ _ _).mp (he _ _ _).mp
  · intro z hz
    exact (h₀.extra (a := conj z) ⟨hz.1,fun h => hz.2 ((ht z).mp h)⟩).imp
      (he _ _ _).mp (he _ _ _).mp
  · exact fun z hz => (he c a z).mp (h₀.change hz)
  exact fun z hz => (he d b z).mp (h₀.probe hz)

variable [TopologicalSpace.SeparableSpace H]

theorem Window.above_bound (g : Window l δ c a d b r h)
    (q : Lower.Source G τ ℱ) (v : Vacuum (ξ T)) (hp : Planes G (ξ T))
    (hg : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ)
    (p : Long (ξ T) 𝓜 l δ C) (hC : 0 ≤ C) (he : Clears G (2*h))
    (hc : Changes (above 0) (slit c a h) (slit d b h) P Q Z) :
    chargeAt (ξ T) (𝓜 P) (𝓜 Q) (𝓜 Z) ≤ ENNReal.ofReal (cost (16384*C) (a+b) r h) := by
  have hh := mul_pos two_pos g.width
  obtain ⟨f,hf⟩ := cover c a g.margin hh
  obtain ⟨j,hj⟩ := cover d b g.margin hh
  have hf' := hf.central g.band
  have hj' := hj.central g.swap.band
  have hd : a+r+(b+r) < |c-d| := by linarith only [g.gap,g.margin]
  have hs := g.swap.priced q v hp hg p hC
  rw [add_comm b a] at hs
  have h₁ := trim q v hf hj g.margin hh hd (by rwa [mul_div_cancel_left₀ h two_ne_zero] :
    Changes (above 0) (slit c a (2*h/2)) (slit d b (2*h/2)) P Q Z)
  refine (h₁.trans (four q v hl hf hj g.b_pos hh hd (he _ hf.roof hf')
    (he _ hj.roof hj') (he _ (hf.roof.join hj.roof) ?_)
    (g.priced q v hp hg p hC) hs)).trans ?_
  · intro z hz
    rcases lt_max_iff.mp (show z.im < max (f z.re) (j z.re) from hz.2) with hj|hj
    · exact hf' ⟨hz.1,hj⟩
    exact hj' ⟨hz.1,hj⟩
  let e := cost (2048*C) (a+b) r h
  rw [show cost (16384*C) (a+b) r h = 8*e by unfold e cost; ring]
  have ht : ENNReal.ofReal (8*e) = 8*ENNReal.ofReal e := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [ht]
  change ENNReal.ofReal e + ENNReal.ofReal e + (ENNReal.ofReal e + ENNReal.ofReal e) +
    (ENNReal.ofReal e + ENNReal.ofReal e + (ENNReal.ofReal e + ENNReal.ofReal e)) ≤ _
  exact le_of_eq (by ring)

theorem Window.bound (g : Window l δ c a d b r h)
    (q : Lower.Source G τ ℱ) (v : Vacuum (ξ T)) (hp : Planes G (ξ T))
    (hg : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ)
    (p : Long (ξ T) 𝓜 l δ C) (hC : 0 ≤ C) (he : Clears G (2*h))
    (hc : Changes (below 0) (slit c a h) (slit d b h) P Q Z) :
    chargeAt (ξ T) (𝓜 P) (𝓜 Q) (𝓜 Z) ≤ ENNReal.ofReal (cost (16384*C) (a+b) r h) := by
  have hu := g.above_bound q v hp hg hl p hC he (reflect_changes hc)
  obtain ⟨U,-,hfix,him⟩ := hl
  have hm (S : Set ℂ) (ho : IsOpen S) : conjugate U (𝓜 S) = 𝓜 (conj ⁻¹' S) := by
    rw [him _ ho]
    congr 1
    ext z
    exact ⟨by rintro ⟨y,hy,rfl⟩; simpa using hy,fun hz => ⟨conj z,hz,by simp⟩⟩
  rwa [← hm _ hc.first,← hm _ hc.second,← hm _ hc.test,chargeAt_fixed U v.unit (hfix T)] at hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
