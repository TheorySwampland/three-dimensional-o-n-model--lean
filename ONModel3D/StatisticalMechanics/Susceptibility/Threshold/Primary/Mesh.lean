module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Critical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Root
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Power.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Signed matching and the two-copy cone for a single primary law.
Only the unit-radius axial comparison is needed to bound the lattice
mesh. Scale covariance is used to identify each separated edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary

open QuantumFieldTheory.SpinField Filter MeasureTheory QFTInfra.Foundation
open Critical Planar.Scaling Planar.Scaling.Thermal
open Critical.Interaction hiding radius
open Planar.Stress Planar.Stress.Insertion.Radial Planar.Stress.Geometry
open NonGaussian (betaChi twoPoint)
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel Growth)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial
open scoped Topology InnerProductSpace
open Planar.Stress.Insertion.Radial.Buffer (mass edge mass_nonneg)
open Planar.Stress.Shear.Net.Quadrature (tile position_tendsto)
open Angular (factorAt slot)
open Wall.Read (gain)

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (h : Realizes ν S f u Q)

include hν hS hf h

private theorem edge_limit (hs : Scales Q (dimension f Q)) (hp : 0 < Equator.Rigid.line Q 1)
    (x y : Point 2) (hxy : x ≠ y) :
    let a i := reciprocal (u i) (h.pos i)
    Tendsto (fun i => factorAt ν S f Q (a i) x * factorAt ν S f Q (a i) y *
      twoPoint ν (tile (a i) x - tile (a i) y)) atTop (𝓝 (2 * edge (dimension f Q) x y)) := by
  intro a
  have ha := vanishing_reciprocal h.strict h.pos
  have he := Equator.Rigid.normalized_twoPoint hν hS hf h.cluster hp hs 0 0 x y hxy
  rw [normalizedKernel,ite_eq_left rfl,interaction_radius] at he
  have ht := Equator.Magnetic.twoPoint_limit hν hS hf ha h.limit.1 hxy
    (position_tendsto ha x) (position_tendsto ha y)
  rw [edge,← he]
  have hh := ht.const_mul (mass (dimension f Q) x * mass (dimension f Q) y * gain Q^2)
  rw [show 2 * (mass (dimension f Q) x * mass (dimension f Q) y *
      ((Real.sqrt (Equator.Rigid.line Q 1))⁻¹ ^ 2 * Equator.Magnetic.kernel Q 2 ![0,0] ![x,y])) =
      (mass (dimension f Q) x * mass (dimension f Q) y * gain Q^2) *
        (2 * Equator.Magnetic.kernel Q 2 ![0,0] ![x,y]) by unfold gain; ring]
  exact hh.congr fun i => by dsimp only [factorAt,a]; ring

private theorem signed (hs : Scales Q (dimension f Q)) (hp : 0 < Equator.Rigid.line Q 1) :
    Angular.Estimate (normalizedKernel Q) (dimension f Q) := by
  intro n q z b C hz hb hC hr
  let a k := reciprocal (u k) (h.pos k)
  let x k := tile (a k) ∘ z
  let w k i := b i * factorAt ν S f Q (a k) (z i)
  let price k i j := if q i = q j then 0 else w k i * w k j * twoPoint ν (x k i - x k j)
  have ht (i j) : Tendsto (fun k => price k i j) atTop
      (𝓝 (2 * slot (dimension f Q) q z b i j)) := by
    by_cases he : q i = q j
    · simp only [price,slot,he,ite_true,mul_zero]
      exact tendsto_const_nhds
    have hn := hz.ne (show i ≠ j from fun heq => he (congrArg q heq))
    have hu := (edge_limit hν hS hf h hs hp _ _ hn).const_mul (b i*b j)
    simp only [price,slot,ite_eq_right he]
    rw [mul_left_comm (2:ℝ) (b i*b j)]
    exact hu.congr fun k => by dsimp only [x,w,a,Function.comp_apply]; ring
  have hu : ∀ᶠ k in atTop, ∀ i, (∑ j, price k i j) ≤ 2*C+1 := by
    refine eventually_all.mpr fun i => ?_
    refine (tendsto_finsetSum Finset.univ (fun j _ => ht i j)).eventually_le_const ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hr i) zero_le_two).trans_lt (lt_add_one _)
  have ha : Length.Return.Active ν := (Wall.Read.Word.experiment hν u).active.exists.choose_spec
  have hh : 0 < gain Q := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  refine le_of_tendsto ((Angular.reading_limit hν hS hf h _ hz q).const_mul (∏ j, b j)) ?_
  filter_upwards [hu] with k hk
  have hw (i) : 0 ≤ w k i :=
    mul_nonneg (hb i) (mul_nonneg (mass_nonneg ..) (mul_nonneg hh.le
      (probeUnit ν S f _).property.le))
  have he := Angular.lattice ha q (x k) hw (le_add_of_nonneg_left
    (show 0 ≤ 2*C by positivity)) hk
  rw [Fintype.card_fin] at he
  simpa only [w,Finset.prod_mul_distrib,mul_assoc] using he

/-- Realize both halves of a spherical reflection with the same mesh,
using the strict power margin before passing to the limit. -/
theorem mesh (hd : 0 < dimension f Q) (hp : 0 < Equator.Rigid.line Q 1) :
    ∃ α : ℝ, Nonempty (Angular.Lattice.Mesh ν (normalizedKernel Q) (dimension f Q) α) := by
  obtain ⟨η,hg⟩ := Growth.of_twist hν Planar.Current.bounded_twist
  obtain ⟨A,hA,ha⟩ := Angular.Lattice.Power.uniform hν hg
  have hh : 0 < gain Q := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  let a i := reciprocal (u i) (h.pos i)
  let b i := gain Q * (probeUnit ν S f (a i)).val
  have ht := (Equator.Rigid.tendsto_axial hν hS hf h.pos h.strict.tendsto_atTop h.limit.1
    (m := u) one_pos (tendsto_const_nhds.congr fun i =>
      (div_self (Nat.cast_pos.mpr (h.pos i)).ne').symm)).const_mul (gain Q^2)
  have he : gain Q ^ 2 * (2 * Equator.Rigid.line Q 1) = 2 := by
    rw [gain,inv_pow,Real.sq_sqrt hp.le,mul_left_comm,inv_mul_cancel₀ hp.ne',mul_one]
  rw [he] at ht
  refine ⟨3/2-η,⟨{
    active := (Wall.Read.Word.experiment hν u).active.exists.choose_spec
    free := hν
    dimension := hd
    lower := by linarith only [hg.small]
    upper := by linarith only [hg.gap]
    sites := fun i => tile (a i)
    measurable := fun i => measurable_translationSite (a i)
    unit := b
    pos := fun i => mul_pos hh (probeUnit ν S f (a i)).property
    control := ⟨max 1 (A*3),le_max_left ..,?_⟩
    limit := fun z hz q => Angular.reading_limit hν hS hf h z hz q
  }⟩⟩
  filter_upwards [ht.eventually_le_const (by norm_num : (2:ℝ)<3)] with i hi x y hxy
  have hb : b i*b i*NonGaussian.Threshold.axial ν (u i) ≤ 3 := by
    simpa only [b,a,← sq,mul_pow,mul_assoc,Equator.Rigid.factor] using hi
  have h₀ := zero_le_one.trans (Angular.Lattice.gap_one (3/2-η) x y)
  refine (mul_le_mul_of_nonneg_left (ha _ (h.pos i) x y hxy) (mul_self_nonneg (b i))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hb hA.le).trans (le_max_right ..)) h₀)
  rw [Angular.Lattice.gap]
  exact le_of_eq (by ring)

omit h in
theorem angular (hQ : Q ∈ primaryLaws ν S f) :
    ∃ (p : Angular.Profile (normalizedKernel Q) (dimension f Q))
      (hu : dimension f Q ≤ 3/4), Angular.Paired p hu := by
  obtain ⟨_,hr⟩ := (Uniqueness.realizes_iff hν hS hf).mp hQ.1
  obtain ⟨hs,hc⟩ := Equator.Rigid.Special.Radial.primary_dimension hν hS hf hQ
  obtain ⟨_,hg⟩ := Growth.of_twist hν Planar.Current.bounded_twist
  obtain ⟨hl,hu,hp,_⟩ := hg.calibrated hν hS hf hQ.1 hs
  have hlow : 1/2 < dimension f Q := by linarith only [hl,hg.gap]
  have hhigh : dimension f Q ≤ 3/4 := by linarith only [hu,hg.gap]
  obtain ⟨_,⟨m⟩⟩ := mesh hν hS hf hr (by linarith only [hlow]) hp
  have hgeo := (Dose.Sphere.Scale.critical hν hS hf hr hs hc).1
  let p : Angular.Profile (normalizedKernel Q) (dimension f Q) :=
    ⟨hgeo,hlow,signed hν hS hf hr hs hp⟩
  exact ⟨p,hhigh,Angular.Lattice.paired m p hhigh⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary
end
