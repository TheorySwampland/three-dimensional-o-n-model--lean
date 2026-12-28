module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Profile
import Mathlib.Tactic.Ring

/-! # Signed frame coordinates for the two moving fronts

Each coordinate map is a translation and a rotation. No extra
reflection symmetry of the sampled lattice entropy is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u : ℝ} {F : Frame} {g : ℝ → ℝ}

def sign : Side → Pole → ℝ
  | .west, .north => -1
  | .west, .south => 1
  | .east, .north => 1
  | .east, .south => -1

def put (F : Frame) (z : ℂ) := Complex.mk (-F.y z) (sign F.d F.p * F.x z)

def graph (F : Frame) (y : ℝ) := -F.graph (sign F.d F.p * y)

theorem abs_sign (d : Side) (p : Pole) : |sign d p| = 1 := by
  cases d <;> cases p <;> simp [sign]

theorem simple (h : Test F) : Simple F.R F.e (graph F) := by
  obtain ⟨s,hs,hg⟩ := h.graph
  refine ⟨sign F.d F.p,-s,abs_sign ..,by rw [abs_neg]; exact hs,?_⟩
  intro y
  rw [graph,hg]
  split <;> simp

theorem put_abs (F : Frame) (z : ℂ) : |(put F z).im| = |F.x z| := by
  simp only [put,abs_mul,abs_sign,one_mul]

theorem put_graph (F : Frame) (z : ℂ) : graph F (put F z).im = -F.graph (F.x z) := by
  have h₁ : sign F.d F.p * (sign F.d F.p * F.x z) = F.x z := by
    rw [← mul_assoc,←sq,←sq_abs,abs_sign,one_pow,one_mul]
  exact congrArg (fun u => -F.graph u) h₁

def Rigid (q : ℂ → ℂ) : Prop := ∃ (v : ℂ) (a : Circle), ∀ z, q z = v + rotation a z

theorem rigid (F : Frame) : Rigid (put F) := by
  let i : Circle := ⟨Complex.I,by
    change Complex.I ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,Complex.norm_I]⟩
  refine ⟨Complex.mk F.b (-(sign F.d F.p * F.a)),?_⟩
  unfold put Frame.x Frame.y
  cases F.p
  · refine ⟨i,fun z => ?_⟩
    cases F.d <;> apply Complex.ext <;>
      simp only [rotation_apply,show (i:ℂ) = Complex.I from rfl,sign,rise,along,
        Complex.add_re,Complex.add_im,Complex.I_mul_re,Complex.I_mul_im] <;> ring
  refine ⟨-i,fun z => ?_⟩
  cases F.d <;> apply Complex.ext <;>
    simp only [rotation_apply,Circle.coe_neg,show (i:ℂ) = Complex.I from rfl,sign,rise,along,
      Complex.add_re,Complex.add_im,neg_mul,Complex.neg_re,Complex.neg_im,
      Complex.I_mul_re,Complex.I_mul_im] <;> ring

theorem Rigid.negative {q : ℂ → ℂ} (h : Rigid q) : Rigid (fun z => -q z) := by
  obtain ⟨v,a,ha⟩ := h
  refine ⟨-v,-a,fun z => ?_⟩
  simp only [ha,rotation_apply,Circle.coe_neg,neg_mul,neg_add]

theorem Rigid.average {q : ℂ → ℂ} {A B : Set ℂ} (h : Rigid q) (ht : TranslationInvariant S)
    (ha : Sweep.Window A) (hb : Sweep.Window B)
    (he : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ B ↔ q z ∈ A) :
    Sweep.average S B = Sweep.average S A := by
  obtain ⟨v,a,ha'⟩ := h
  have hw : Sweep.Window (q ⁻¹' A) := by
    rw [funext ha']
    refine ⟨ha.measurable.preimage (measurable_const.add (rotation a).continuous.measurable),?_⟩
    obtain ⟨M,hM⟩ := ha.bounded.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨M + ‖v‖,?_⟩
    intro z hz
    have h₁ := norm_sub_le (v + rotation a z) v
    rw [add_sub_cancel_left,LinearIsometryEquiv.norm_map] at h₁
    exact h₁.trans (add_le_add (hM _ hz) le_rfl)
  have he' : B =ᵐ[volume] q ⁻¹' A := he
  refine Eq.trans ?_ (average_rigid ht ha hw v a (fun z => by rw [mem_preimage,ha']))
  exact integral_congr_ae ((sites_ae_eq hb hw he').mono (fun _ h₁ => congrArg S h₁))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front
end
