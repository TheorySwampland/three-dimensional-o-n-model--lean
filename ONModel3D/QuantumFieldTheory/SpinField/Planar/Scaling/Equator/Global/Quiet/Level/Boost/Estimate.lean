module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Rotation.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import UniqueCFT.Conformal.WordVacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The separated-band estimate at arbitrary small widths and
separations. Choose all geometric constants before the exponent
in the source bound. -/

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
open Filter
open scoped Topology

def Priced (X : H) (M : Set ℂ → VonNeumannAlgebra H) (l δ C : ℝ) : Prop :=
  ∀ c d a b r h : ℝ, |c| ≤ 1/10 → |d| ≤ 1/10 → 0 < a → 0 < b →
    0 < r → a+b+r ≤ l → h ∈ Ioc 0 (δ*r) → a+b+1000000*r ≤ |c-d| →
    ∀ P Q Z : Set ℂ, Changes (below 0) (slit c a h) (slit d b h) P Q Z →
      chargeAt X (M P) (M Q) (M Z) ≤ ENNReal.ofReal (cost C (a+b) r h)

def Estimate (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∃ l δ C : ℝ, 0 < l ∧ 0 < δ ∧ 0 < C ∧
    ∀ σ ∈ Ioo (0:ℝ) 1, ∀ᶠ T : ℝ in atTop,
      let m := T^(1/(3-Δ))
      let b := m^(-σ)
      Priced (ξ T) (planeNet G.net) l δ (C*(m*b)^36)

def Transport (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (_ : ℝ) : Prop :=
  ∀ T : ℝ, 1 ≤ T → Planes G (ξ T)

theorem estimate [TopologicalSpace.SeparableSpace H] {ξ : ℝ → H} {F : ℝ → ℝ} {Δ : ℝ}
    (q : Lower.Source G τ ℱ) (v : ∀ T, Vacuum (ξ T))
    (hp : Transport G ξ F Δ) (hg : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, Clears G h) (ho : Apertures G ξ F Δ) :
    Estimate G ξ F Δ := by
  obtain ⟨l,δ,C,h₁,h₂,h₃,hu⟩ := ho
  obtain ⟨e,he,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  have he₀ : 0 < e := he
  refine ⟨min (1/1000000) (min (l/10000) (e/4)),min (1/1600) (δ/16),
    16384*C,by positivity,by positivity,by positivity,fun σ hσ => ?_⟩
  filter_upwards [hu σ hσ,eventually_ge_atTop 1] with T hT ht
  intro m b c d a b' r h hc hd ha hb hr hm hw hj P Q Z hz
  obtain ⟨hm,hm'⟩ := le_min_iff.mp hm
  obtain ⟨hq,ht'⟩ := le_min_iff.mp hm'
  have hy := hw.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
  have hz' := hw.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)
  have g : Window l δ c a d b' r h := ⟨hc,hd,ha,hb,hm,by linarith only [hq],hr,hw.1,
    by linarith only [hy],by linarith only [hz'],hj⟩
  have he' : Clears G (2*h) := hh (show 2*h ∈ Ioo (0:ℝ) e from
    ⟨mul_pos two_pos hw.1,by linarith only [hy,ht',ha,hb,hr]⟩)
  rw [mul_assoc]
  exact g.bound q (v T) (hp T ht) hg hl hT (mul_nonneg h₃.le (by positivity)) he' hz

open Critical Critical.Interaction NonGaussian MeasureTheory

theorem of_planes {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ho : OnSource hν hS hp P Apertures) (hb : OnSource hν hS hp P Transport) :
    OnSource hν hS hp P Estimate := by
  intro hP Δ hd hc t ht hlim hz U hu W hW ρ hρ x X r ha G K hD hY
  have h₁ := ho hP Δ hd hc t ht hlim hz U hu W hW ρ hρ x X r K hD hY
  have h₂ := hb hP Δ hd hc t ht hlim hz U hu W hW ρ hρ x X r K hD hY
  have hg := Disk.rotations hν hS hp hP Δ hd hc t ht hlim hz U hu W hW ρ hρ x X r K hD hY
  have hl := Disk.Rotation.line hν hS hp hP Δ hd hc t ht hlim hz U hu W hW ρ hρ x X r K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hlim hz hu hW ht
    (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hlim hz hu hW ht fun n => Real.exp_neg (t n)
  exact estimate q (fun _ => UniqueCFT.Entropy.PulseWord.Algebra.vacuum (Sphere.vector_norm ..))
    h₂ hg hl (clears q hν (ht.mono_left hu) (Light.Plane.nested_le U hW)) h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
