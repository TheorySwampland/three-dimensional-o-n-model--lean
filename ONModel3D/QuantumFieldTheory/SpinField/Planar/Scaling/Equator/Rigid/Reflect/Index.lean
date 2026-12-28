module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Site
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! An exponent determined by just the one- and two-unit axis readings.
Their ratio is taken before passage to any cluster law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

open Critical Critical.Interaction Collision Filter NonGaussian Threshold
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {u : ℕ → ℕ} {η Δ : ℝ}

def axisIndex (ν : State) (j : ℕ) :=
  Real.log (axial ν (j+1) / axial ν (2 * (j+1))) / (2 * Real.log 2)

def index (Q : FieldLaw 2) := Real.log (line Q 1 / line Q 2) / (2 * Real.log 2)

def sites (ν : State) (j : ℕ) : Kernel 2 :=
  fun _ l x => siteReading ν l x (j+1)

variable (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)

include hg hν hS hp

theorem index_eq (hQ : Q ∈ clusterLaws ν S p) (hs : Scales Q Δ) : index Q = Δ := by
  have h₁ := hg.unit hν hS hp hQ
  have h₂ := (Real.log_pos (show (1:ℝ) < 2 by norm_num)).ne'
  have h₃ := Real.rpow_pos_of_pos (two_pos (α := ℝ)) (-2 * Δ)
  have he : line Q 1 / line Q 2 = ((2:ℝ) ^ (-2 * Δ))⁻¹ := by
    rw [line_of_scales hν hS hp hQ hs _ two_pos]
    field_simp
  rw [index, he, Real.log_inv, Real.log_rpow two_pos]
  field_simp

theorem axisIndex_limit (hu : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (u i))) atTop (𝓝 Q)) :
    Tendsto (axisIndex ν ∘ u) atTop (𝓝 (index Q)) := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨_, vanishing hu, hl⟩
  have h₁ := hg.unit hν hS hp hQ
  have h₂ := (hg.strict hν hS hp hQ).positive 2 two_pos
  let n := fun i => u i + 1
  have hn (i) : 0 < n i := Nat.succ_pos _
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono (fun i => Nat.le_succ (u i)) hu
  have ha := tendsto_axial hν hS hp hn ht hl (m := n) one_pos
    (tendsto_const_nhds.congr fun i => (div_self (Nat.cast_pos.mpr (hn i) : (0:ℝ) < n i).ne').symm)
  have hb := tendsto_axial hν hS hp hn ht hl (m := fun i => 2 * n i) two_pos
    (tendsto_const_nhds.congr fun i => by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (hn i)).ne'])
  have hd := ha.div hb (mul_pos two_pos h₂).ne'
  rw [mul_div_mul_left _ _ two_ne_zero] at hd
  refine ((hd.log (div_pos h₁ h₂).ne').div_const (2 * Real.log 2)).congr fun i => ?_
  rw [Pi.div_apply, factor, mul_div_mul_left _ _ (pow_ne_zero 2
    (probeUnit ν S p (reciprocal (n i) (hn i))).property.ne')]
  rfl

theorem sites_along (hu : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (u i))) atTop (𝓝 Q)) :
    Along (sites ν) (axisIndex ν) u (normalizedKernel Q) (index Q) := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨_, vanishing hu, hl⟩
  refine ⟨axisIndex_limit hg hν hS hp hu hl, ?_⟩
  intro n l x hx
  have ha := vanishing hu
  have hk := axialUnit_kernel hν hS hp ha hl (hg.unit hν hS hp hQ) l hx
    (Magnetic.rounded_limit ha (Y := fun _ => x) tendsto_const_nhds)
  refine hk.congr fun i => ?_
  simp only [Function.comp_apply, sites, siteReading, dite_eq_left (Nat.succ_pos _),
    axialUnit, mesh, reciprocal]
  rw [meshRadius_reciprocal _ (Nat.succ_pos _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect
end
