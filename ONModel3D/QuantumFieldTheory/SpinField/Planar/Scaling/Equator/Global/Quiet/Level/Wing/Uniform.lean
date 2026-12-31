module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Total
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose one duration, one outer display scale and one common
constant before the source exponent. In particular the bounds
hold at all sufficiently small radii at the same source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing

open Set Real Filter Biarc Loop.Time
open Strong.Hinge (Priced Integrated)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {F : ℝ → ℝ} {Δ A B C l₀ δ : ℝ}
    {M : Set ℂ → VonNeumannAlgebra H} {X : H}
    {τ : ℕ → ℝ} {V : Filter Light.Index}

theorem priced_mono (h : Priced X M l₀ δ A) (hab : A ≤ B) :
    Priced X M (min l₀ 1) (min δ 1) B := by
  intro l hl w hw hu
  have hi := hu.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg l))
  have hh : w ≤ l := by
    refine hu.trans ?_
    have ht := hl.2.trans (min_le_right ..)
    linarith only [mul_le_mul_of_nonneg_right (min_le_right δ 1) (sq_nonneg l),
      mul_le_of_le_one_right hl.1.le ht]
  have hg := log_nonneg ((le_div_iff₀ hw).mpr (by rwa [one_mul]) : 1 ≤ l/w)
  exact (h l ⟨hl.1,hl.2.trans (min_le_left ..)⟩ w hw hi).mono
    (mul_le_mul_of_nonneg_right hab (by positivity))

theorem uniform_mono (h : Pivot.Uniform X M A) (hab : A ≤ B) :
    Pivot.Uniform X M B := by
  intro N c d Y g hn hx hs hr ho hy hd
  exact (h g hn hx hs hr ho hy hd).trans (ENNReal.ofReal_le_ofReal hab)

def Ready (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (Δ : ℝ) :=
  ∃ l t w l₀ δ C : ℝ, Duration l ∧ l ≤ 1/10^16 ∧ Size l₀ δ t w ∧ 0 < C ∧
    ∀ σ ∈ Ioo (0:ℝ) 1, ∀ᶠ T : ℝ in atTop,
      let m := T^(1/(3-Δ))
      let d := C*(m*m^(-σ))^36
      Setting G ξ T d ∧ Priced (ξ T) (planeNet G.net) l₀ δ d

theorem ready (q : Lower.Source G τ V) (hc : Corner.Circles G)
    (hv : ∀ T, Vacuum (ξ T)) (hr : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ)
    (h : Pivot.Transverse G ξ F Δ) (k : Integrated G ξ F Δ) : Ready G ξ F Δ := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨l₀,δ,b,h₀,hd,hb,k⟩ := k
  obtain ⟨l,ht,ht'⟩ := short_duration
  obtain ⟨t,h₁⟩ := sizes (lt_min h₀ zero_lt_one) (lt_min hd zero_lt_one)
  obtain ⟨w,hw⟩ := h₁.exists
  refine ⟨l,t,w,_,_,a+b,ht',ht.2,hw,by positivity,fun σ hσ => ?_⟩
  filter_upwards [h σ hσ,k σ hσ] with T hu hp
  intro m d
  have hh : 0 ≤ (m*m^(-σ))^36 := by positivity
  have hi : a*(m*m^(-σ))^36 ≤ d := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb.le) hh
  have hj : b*(m*m^(-σ))^36 ≤ d := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) hh
  exact ⟨⟨⟨τ,V,⟨q⟩⟩,hv T,hr,hl,hc,(mul_nonneg ha.le hh).trans hi,uniform_mono hu hi⟩,
    priced_mono hp hj⟩

def Coarse (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (Δ : ℝ) :=
  ∃ l w C : ℝ, Duration l ∧ w ∈ Ioc (0:ℝ) (1/10^80) ∧ 0 < C ∧
    ∀ σ ∈ Ioo (0:ℝ) 1, ∀ᶠ T : ℝ in atTop,
      let m := T^(1/(3-Δ))
      ∀ r ∈ Ioc (0:ℝ) w, Tip.Total (ξ T) (planeNet G.net) l r
        (C*(m*m^(-σ))^36*r*log (exp 1/r))

theorem Ready.coarse [TopologicalSpace.SeparableSpace H] (h : Ready G ξ F Δ) :
    Coarse G ξ F Δ := by
  obtain ⟨l,t,w,l₀,δ,C,hl,ht,hw,hC,he⟩ := h
  refine ⟨l,w,10^92*C,hl,hw.small,by positivity,fun σ hσ => ?_⟩
  filter_upwards [he σ hσ] with T hT
  intro m r hr
  obtain ⟨s,hp⟩ := hT
  rw [mul_assoc (10^92:ℝ) C]
  exact total s hp hl ht (hw.shrink hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing
end
