module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Dipole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse.Circle
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! Balance a separated word by a collapsing dipole on a common
sphere. Both fusion limits use the same moving endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral

open Critical Critical.Interaction Collision Filter NonGaussian
open QFTInfra.Foundation (Point Config)
open Reflect (channel injective)
open Fuse (pair prepend extend)
open UniqueCFT.Kelvin (positions inv_bijective)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {n : ℕ} {x : Config 2 n} {a c : Point 2} {s : ℝ}

theorem complete_surface (hs : 0 < s) (hi : Function.Injective x) (hx : size x = s)
    (ha : radius a = (Real.sqrt s)⁻¹) (hc : radius c = (Real.sqrt s)⁻¹) (hne : a ≠ c)
    (ha' : ∀ i, a ≠ x i) (hc' : ∀ i, c ≠ x i) :
    Surface (prepend a c x) := by
  refine ⟨Fuse.distinct hi hne ha' hc', ?_⟩
  simp only [size, prepend, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ha, hc]
  unfold size at hx
  rw [hx, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']

theorem sphere_away (x : Config 2 n) {r : ℝ} (hr : 0 < r) :
    ∃ a : Point 2, radius a = r ∧ (∀ i, a ≠ x i) ∧ ∃ᶠ c in 𝓝[≠] a, radius c = r := by
  obtain ⟨v,hv,hx,hh⟩ := Fuse.circle (r⁻¹ • x)
  have he (w : Point 2) (hw : radius w = 1) : radius (r • w) = r :=
    (Stress.Geometry.radius_smul hr.le w).trans ((congrArg (r * ·) hw).trans (mul_one r))
  refine ⟨r • v, he v hv, ?_, ?_⟩
  · intro i h
    apply hx i
    change v = r⁻¹ • x i
    rw [← h, inv_smul_smul₀ hr.ne']
  have ht : Tendsto (fun w : Point 2 => r • w) (𝓝[≠] v) (𝓝[≠] (r • v)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_const_smul r).tendsto v).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact fun h => hw (smul_right_injective _ hr.ne' h)
  exact ht.frequently (hh.mono he)

variable {ι : Type} {l : Filter ι} {b : ι → Point 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hu : 0 < line Q 1)

include hν hS hp hQ hu

theorem opposite_limits (σ : Fin n → Bool)
    (hi : Function.Injective x) (ha : a ≠ 0) (hx : ∀ i, a ≠ x i)
    (ht : Tendsto b l (𝓝 a)) (hn : ∀ᶠ i in l, a ≠ b i) :
    let K := normalizedKernel Q
    Tendsto (fun i => channel K (extend σ) (prepend a (b i) x) / pair K a (b i)) l
      (𝓝 (channel K σ x)) ∧
    Tendsto (fun i => channel K (extend σ) (positions (prepend a (b i) x)) /
      pair K (UniqueCFT.Kelvin.inv a) (UniqueCFT.Kelvin.inv (b i))) l
      (𝓝 (channel K σ (positions x))) := by
  let I := UniqueCFT.Kelvin.inv
  have hf : Fuse.Bounded (normalizedKernel Q) := (Visible.samples hν hS hp hu hQ).bounded hν
  have hk : FirstZero.Ball.Analytic (normalizedKernel Q) := normalized_analytic hν hS hp hQ
  have hd := Visible.normalized_singular hν hS hp hQ hu
  have hi' : Tendsto (I ∘ b) l (𝓝 (I a)) :=
    (UniqueCFT.Kelvin.inv_smooth ha).continuousAt.tendsto.comp ht
  have hn' : ∀ᶠ i in l, I a ≠ I (b i) := hn.mono fun _ h => inv_bijective.1.ne h
  have hs : Tendsto b l (𝓝[≠] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, hn.mono fun _ h => Ne.symm h⟩
  have hs' : Tendsto (I ∘ b) l (𝓝[≠] I a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hi', hn'.mono fun _ h => Ne.symm h⟩
  refine ⟨hf.ratio hk σ hi hx ht hn ((hd a).comp hs), ?_⟩
  have h := hf.ratio hk σ (injective hi) (fun i => inv_bijective.1.ne (hx i))
    hi' hn' ((hd (I a)).comp hs')
  have he (i : ι) : positions (prepend a (b i) x) =
      prepend (I a) (I (b i)) (positions x) := Fuse.prepend_map I a (b i) x
  refine h.congr ?_
  intro i
  rw [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral
