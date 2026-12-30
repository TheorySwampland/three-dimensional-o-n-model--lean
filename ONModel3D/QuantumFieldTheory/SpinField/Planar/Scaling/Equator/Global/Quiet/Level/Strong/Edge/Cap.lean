module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Edge.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Stereo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Normalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Put a round cap around a transverse pair. Its radius can be
chosen to give exact duality and its price depends only on the
upper bound on the size of the pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Edge

open Set Real Metric
open Strong.Opening (frameCharge)
open UniqueCFT.Entropy.PulseWord.Algebra (join)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x : H}
    {N V R : Set ℂ} {c : ℂ} {u : Circle} {s d C K b β : ℝ} {k : ℕ}

local notation "𝓜" => planeNet G.net

open Biarc Loop.Time MeasureTheory Matrix WithLp
open Corner (Rotations)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped RealInnerProductSpace

theorem center (c : ℂ) : ∃ f : Frame, f.base = stereo c := by
  suffices h : ∃ y : Space, ⟪y,y⟫ = 1 ∧ ⟪stereo c,y⟫ = 0 by
    obtain ⟨y,hy,hh⟩ := h
    exact ⟨⟨stereo c,y,1,Chord.Mark.base_unit _,hy,hh,one_pow _⟩,rfl⟩
  by_cases h : c = 0
  · refine ⟨toLp 2 ![0,1,0],?_,?_⟩
    · rw [dot,vec3_dotProduct]
      norm_num
    rw [real_inner_comm,stereo_inner,h]
    norm_num
  refine ⟨toLp 2 ![0,-c.im/‖c‖, c.re/‖c‖],?_,?_⟩
  · rw [dot,vec3_dotProduct]
    change 0*0 + (-c.im/‖c‖) * (-c.im/‖c‖) + c.re/‖c‖*(c.re/‖c‖) = 1
    have he := norm_pos_iff.mpr h
    field_simp
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  rw [real_inner_comm,stereo_inner]
  change (0*(4-‖c‖^2)+(-c.im/‖c‖)*(4*c.re)+c.re/‖c‖*(4*c.im))/(4+‖c‖^2) = 0
  have he := norm_pos_iff.mpr h
  field_simp
  ring

theorem anchor (hc : ‖c‖ ≤ 4) : -(3/4:ℝ) ≤ stereo c 0 := by
  rw [stereo_zero,le_div_iff₀ (by positivity : 0 < 4+‖c‖^2)]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hc 2]

variable [TopologicalSpace.SeparableSpace H] {τ : ℕ → ℝ} {W : Filter Light.Index}
    {ξ : ℝ → H}

theorem exact_disk (q : Lower.Source G τ W) (hc : ‖c‖ ≤ 4)
    {f : Frame} (hf : f.base = stereo c) (hs : 0 < s) (hu : 2*s ≤ 1/100) :
    ∃ r ∈ Ioo s (2*s), DualAt 𝓜 (f.disk r) := by
  have hh : -(3/4:ℝ) ≤ f.base 0 := by rw [hf]; exact anchor hc
  have ht := Refined.Dual.countable_exception q (I := Ioo s (2*s)) (D := f.disk)
    (fun _ hr => f.disk_bounded hh (hr.2.le.trans hu)) (fun _ _ => f.disk_open _)
    (fun _ hr => ⟨c,by
      change ‖stereo c - f.base‖ < _
      rw [hf,sub_self,norm_zero]
      exact hs.trans hr.1⟩) (by
        intro r _ t _ h z hz
        have hi : closure (f.disk r) ⊆ {y | ‖stereo y - f.base‖ ≤ r} :=
          closure_minimal (fun _ h => (show ‖_ - _‖ < r from h).le)
            (isClosed_le (stereo_continuous.sub continuous_const).norm continuous_const)
        exact lt_of_le_of_lt (hi hz) h)
  by_contra h
  have hi : (Ioo s (2*s)).Countable := by
    refine ht.mono ?_
    exact fun r hr => ⟨hr,fun he => h ⟨r,hr,he⟩⟩
  have hz := hi.measure_zero volume
  rw [Real.volume_Ioo] at hz
  exact (ENNReal.ofReal_pos.mpr (by linarith only [hs] : 0 < 2*s-s)).ne' hz

theorem cap (q : Lower.Source G τ W) (hr : Rotations G ξ)
    (hc : ‖c‖ ≤ 4) (hs : 0 < s) (hu : 2*s ≤ 1/100) :
    ∃ R : Set ℂ, IsOpen R ∧ DualAt 𝓜 R ∧ ball c s ⊆ R ∧
      ∃ r ∈ Icc s (4*s), ∃ U : Motion H, U G.vacuum = G.vacuum ∧
        (∀ T, U (ξ T) = ξ T) ∧ conjugate U (𝓜 R) = 𝓜 (ball 0 r) := by
  obtain ⟨f,hf⟩ := center c
  obtain ⟨r,hr',he⟩ := exact_disk q hc hf hs hu
  have hh : -(3/4:ℝ) ≤ f.base 0 := by rw [hf]; exact anchor hc
  obtain ⟨e⟩ := Frame.move hr hh (Hinge.axial_ok f) rfl
  have hi := hr'.2.le.trans hu
  obtain ⟨d,hd,hk⟩ := Hinge.axial_radius f (show r ∈ Ioc (0:ℝ) (1/100) from
    ⟨hs.trans hr'.1,hi⟩)
  refine ⟨_,f.disk_open r,he,?_,d,⟨hr'.1.le.trans hd.1,
    by linarith only [hd.2,hr'.2]⟩,e.unitary,e.vacuum,e.source,?_⟩
  · intro z hz
    change ‖stereo z - f.base‖ < r
    rw [hf]
    rw [mem_ball,dist_eq_norm] at hz
    exact (Chord.contract z c).trans_lt (hz.trans hr'.1)
  rw [e.image (f.disk_open r) (Hinge.disk_mono f hi),Hinge.move_disk e hi,hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Edge
