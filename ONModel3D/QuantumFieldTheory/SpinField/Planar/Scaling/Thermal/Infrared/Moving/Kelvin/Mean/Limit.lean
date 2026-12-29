module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Dominated

/-! Vacuum readings of the inverted probes are the original cylinder
words at the inverted points. A common Wick bound passes pointwise
convergence to square-mean convergence on compact inner sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace
open Stress.Geometry
open Stress.Shear.Net.Quadrature (tile)
open Stress.Insertion.Radial.Buffer (mass)
open NonGaussian (twoPoint)
open NonGaussian.Dipole (corr)
open Uniqueness.Rank.Radial Angular
open Angular.Lattice (Probe Angle mean scalar gap)
open Angular.Response (domain cost major)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Replica.Matching (charge)

variable {n : ℕ} {D : Set (Point 2)} {α C B Δ : ℝ} {a b : Spacing} {ν π : Bond.State}
    {ξ : Probe}

open Stress (magneticExtension)
open Stress.Insertion.Radial (Good inv_injective state_smooth)
open Stress.Insertion.Radial.Buffer (basis basis_inner)
open Dose.Neutral.Dipole (vacuum emptyWord)
open Dose.Neutral.Fourier (cosine)
open Angular.Response (moment point safe)
variable {K : Critical.Interaction.Kernel 2}

theorem vacuum_eq (h : Dose.Leg.Geometry K Δ) (q : Fin n → Bool)
    {z : Config 2 n} (hz : Good z) :
    moment (vacuum K Δ) q z = Angular.reading K Δ q (inversion ∘ z) := by
  let a : Sheet := ⟨n,q,z,hz⟩
  have he : basis (magneticExtension K) Δ emptyWord = vacuum K Δ := by
    have hw : Stress.Insertion.Radial.Buffer.weight Δ emptyWord = 1 := by
      change (∏ k : Fin 0, mass Δ (emptyWord.point k)) = 1
      simp
    rw [basis,hw,one_smul]
    rfl
  change ⟪vacuum K Δ,a.mass Δ • cosine K Δ a.z a.q⟫_ℝ = Angular.reading K Δ a.q a.outer
  rw [← Angular.part_eq,← he,real_inner_comm,Angular.part,Angular.reading,sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [real_inner_smul_left,basis_inner h.conformal]
  erw [Fin.append_right_nil (a.word l).label emptyWord.label rfl,
    Fin.append_right_nil (a.word l).outer emptyWord.point rfl]
  rfl

theorem moment_continuous (h : Dose.Leg.Geometry K Δ)
    (hd : ∀ z ∈ D, z ≠ 0 ∧ radius z < 1) (x : Dose.Leg.Magnetic K Δ) (q : Fin n → Bool) :
    ContinuousOn (moment x q) (safe (interior D) n) := by
  intro z hz
  have hg : Good z := ⟨hz.1,fun i => (hd _ (interior_subset (hz.2 i))).1,
    fun i => (hd _ (interior_subset (hz.2 i))).2⟩
  apply ContinuousAt.continuousWithinAt
  unfold moment point cosine
  unfold ContinuousAt
  refine tendsto_const_nhds.inner (𝕜 := ℝ) ?_
  refine (tendsto_finsetProd Finset.univ fun i _ => Angular.mass_limit tendsto_id hg Δ i).smul ?_
  exact tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_const_nhds.smul (state_smooth h.conformal i hg).continuousAt.tendsto

section Limit
variable {ι : Type*} {l : Filter ι} {v : ι → Bond.State} {r c : ι → Spacing}

def Reads (l : Filter ι) (v : ι → Bond.State) (r c : ι → Spacing)
    (K : Critical.Interaction.Kernel 2) (Δ : ℝ) (q : Fin n → Bool) : Prop :=
  ∀ z : Config 2 n, Function.Injective z →
    Tendsto (fun i => (∏ j, mass Δ (z j) * (c i).val) *
      corr (v i) (charge q (tile (r i) ∘ z))) l (𝓝 (Angular.reading K Δ q z))

theorem mean_limit (h : Dose.Leg.Geometry K Δ) (q : Fin n → Bool)
    (hr : Reads l v r c K Δ q) {z : Config 2 n} (hz : Good z) :
    Tendsto (fun i => mean (v i) (Response.mark Δ unit (r i) (c i) q z)) l
      (𝓝 (moment (vacuum K Δ) q z)) := by
  rw [vacuum_eq h q hz]
  refine (hr _ (Stress.Insertion.Radial.inv_injective.comp hz.1)).congr fun i => ?_
  rw [Response.mean_mark]
  simp only [Function.comp_def,Response.site,show unit.val = 1 from rfl,one_smul,
    Finset.prod_mul_distrib,Fin.prod_const,mul_assoc]
end Limit

theorem strong {v : ℕ → Bond.State} {r c : ℕ → Spacing}
    (h : Dose.Leg.Geometry K Δ) (hl : 0 < α) (hu : α < 3/2) (hC : 0 ≤ C)
    (hs : ∀ᶠ i in atTop, Length.Return.Active (v i) ∧ Scaled (v i) α C (r i) (c i))
    (hD : IsCompact D) (hd : ∀ z ∈ D, z ≠ 0 ∧ radius z < 1)
    (q : Fin n → Bool) (hr : Reads atTop v r c K Δ q) :
    Response.Strong atTop D (interior D)
      (fun i z => mean (v i) (Response.mark Δ unit (r i) (c i) q z))
      (moment (vacuum K Δ) q) := by
  obtain ⟨B,hB,hb⟩ := mass_bound hD hd Δ
  obtain ⟨H,hm,hh⟩ := major_on hD hl hu C B q
  have ha := Response.dominated (μ := domain D n) (f := moment (vacuum K Δ) q)
    (F := fun i z => mean (v i) (Response.mark Δ unit (r i) (c i) q z))
    (.of_forall fun i => (scalar (v i)).continuous.measurable.comp
      (measurable_mode (Response.probe Δ unit (r i) (c i)) q).measurable)
    ((distinct hD n).mono fun z hz => mean_limit h q hr
      ⟨hz.1,fun j => (hd _ (hz.2 j)).1,fun j => (hd _ (hz.2 j)).2⟩)
    hm (hs.mono fun _ hi => hh (hi.2.probe_bound hd hl hC hB hb) hi.1)
  exact ⟨moment_continuous h hd _ q,ha.1,ha.2.1,ha.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Mean
end
