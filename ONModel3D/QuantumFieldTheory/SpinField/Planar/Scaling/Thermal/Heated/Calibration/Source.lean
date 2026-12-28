module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Anchor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection

/-! One-dose identification with no amplitude input. Only unnormalized
products of the lattice charges are compared on a sparse set of degrees.
The second sequence realizes the critical law in the given probe unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Dose (OneArm Forest)
open Reheat (profile)
open Reheat.Sparse (Compare)
open Anchor (band mesh Single Touch)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ}
    {t η δ : ℝ} {u v : ℕ → ℕ} {P Q R : FieldLaw 2}

def Ratios (h : HeatedLimit ν S p T t u Q P) : Prop :=
  ∀ v : ℕ → ℕ, StrictMono v → ∀ hv : ∀ i, 0 < v i,
    HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S p) (reciprocal (v i) (hv i))) Q →
    ∃ᶠ m in atTop, Compare (band T t u) (mesh u h.pos) (band T t v) (mesh v hv) m

theorem touch {f g : ℕ → ℝ} {x : ℝ} (hf : Tendsto f atTop (𝓝 x))
    (hg : Tendsto g atTop (𝓝 x)) : Touch f g := by
  have ha := hf.comp (tendsto_fst : Tendsto Prod.fst (atTop ×ˢ (atTop : Filter ℕ)) atTop)
  have hb := hg.comp (tendsto_snd : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ atTop) atTop)
  have hu := (ha.sub hb).abs
  rw [sub_self,abs_zero] at hu
  exact fun _ hε => (hu.eventually_le_const hε).frequently

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hg : Equator.Rigid.Growth ν η) (hb : Bond.Recovers ν hS p)
    (ha : OneArm ν) (hf : ∀ᶠ M in atTop, Forest ν (Unit.T ν) M) (ht : 0 < t)
    (h : HeatedLimit ν S p (Unit.T ν) t u Q P)

include hν hp hb ha hf ht h

theorem info : Sharp P Q ∧ 0 < profile P 1 := by
  obtain ⟨Δ,e,hd,_,hu,_,he,_,hr⟩ := hb.joint hν hp h.strict h.critical
  have hy : 0 < 3-e := by linarith only [(lt_min_iff.mp he).2]
  have hT := hb.tendsto_T hν hp
  have hs := hb.scales hν hp h.cluster hd
  have hΔ : Δ < 3/2 := by linarith only [hu]
  have hw := Dose.anchor hν hS hp hT hy hr ha hf ht.le h hs hΔ
  exact ⟨sharp hν hS hp hT ht.le h hy hr ha hf hs hΔ,
    Dose.profile_positive hν hS hp h hT ht.le hw one_pos⟩

include hg

theorem Ratios.single (hr : Ratios h) : Single h := by
  intro v hv hvp hc
  have hT := hb.tendsto_T hν hp
  obtain ⟨k,R,hk,h'⟩ := joint_subseq hν hS hp hT ht hv hvp hc
  have he := hr (v ∘ k) h'.strict h'.pos h'.critical
  refine ⟨k,hk,⟨1,one_pos,?_⟩,he⟩
  obtain ⟨m,hm,hpos⟩ := (he.and_eventually (eventually_ge_atTop 1)).exists
  obtain ⟨hP,h₁⟩ := info hν hS hp hb ha hf ht h
  obtain ⟨hR,h₂⟩ := info hν hS hp hb ha hf ht h'
  have hu := calibrate hν hS hp hg hT ht.le h h' hP hR h₁ h₂ hpos hm
  have hl := Reheat.axis_limit hν hS hp h hT ht.le 1 one_pos
  rw [hu] at hl
  exact touch hl (Reheat.axis_limit hν hS hp h' hT ht.le 1 one_pos)

theorem Ratios.consistent (hr : Ratios h) (hs : Reheat.Strict (profile P) δ) :
    Heat.Consistent ν S p Q := by
  obtain ⟨_,_,hd,_⟩ := hb.joint hν hp h.strict h.critical
  exact (hr.single hν hS hp hg hb ha hf ht h).consistent hν hS hp hg hb hd ht h hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration
end
