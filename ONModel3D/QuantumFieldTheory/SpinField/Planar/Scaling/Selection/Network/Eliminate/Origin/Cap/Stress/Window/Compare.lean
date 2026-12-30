module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Conserve
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith

/-! Compare the original functional with the one obtained by including
all stress probes in the input. The labels are kept in list order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (Measured axialUnit)
open Planar.Stress.Fixed (Observable)
open Planar.Stress (position)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ R A K : ℝ} {m : Mesh ν F p Q R} {X : ℕ → Observable}
    {U : Ultrafilter ℕ} {Λ : Table →ₗ[ℝ] ℝ} {n : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Thermal.Exclusion.Delete.Exterior hiding position
open Thermal.Exclusion.Delete.Exterior.Shell (Slots Valid)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready)
open Planar.Stress.Multiple.Expansion.Window (Block)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Equator.Rigid (normalizedKernel)

variable {u : Slots} {B M κ δ ρ t e : ℝ} {b : Block}
    {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table}

def marks (u : Slots) (b : Block) : Fin (u.length + b.n) → Mark :=
  Fin.append (fun j => .inr (u.get j).2) (fun j => .inl (b.l j))

def config (R : ℝ) (u : Slots) (ρ t : ℝ) (x : Config 2 n) : Config 2 (u.length+n) :=
  Fin.append (centre R u ρ t) x

theorem config_continuous (R : ℝ) (u : Slots) (ρ t : ℝ) :
    Continuous (config (n := n) R u ρ t) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.addCases with
  | left i =>
    simp only [config, Fin.append_left]
    exact continuous_const
  | right i =>
    simp only [config, Fin.append_right]
    exact continuous_apply i

theorem config_free (hR : 0 < R) (hr : Ready ρ t) (hu : Valid u)
    {x : Config 2 n} (hx : Free₀ (128*R) x) :
    Free₀ R (config R u ρ t x) := by
  have hi : Function.Injective (centre R u ρ t) := fun i j h =>
    point_injective hu (hr.injective (hu.2 _ (point_mem u i)) (hu.2 _ (point_mem u j))
      (smul_right_injective (Point 2) hR.ne' h))
  have hf (i) : 10*(128*R) < ‖x i‖ := hx.2 i
  refine ⟨Fin.append_injective_iff.mpr ⟨hi,hx.1,?_⟩,?_⟩
  · intro i j hij
    linarith only [(centre_norm hR hr hu i).2,hf j,congrArg norm hij,hR]
  · intro i
    cases i using Fin.addCases with
    | left i =>
      rw [config,Fin.append_left]
      show 10*R < ‖centre R u ρ t i‖
      linarith only [hR,(centre_norm hR hr hu i).1]
    | right i =>
      rw [config,Fin.append_right]
      show 10*R < ‖x i‖
      linarith only [hR,hf i]

theorem probes_monic (Δ : ℝ) (W : Fin 3 → Fin 3 → Table) (R : ℝ) (u : Slots) (ρ t e : ℝ)
    (b : Block) (x : Config 2 b.n) :
    probes Δ W R u ρ t e * monic b.l x =
      (R^3)^u.length • array Δ W (fun _ => e) (marks u b) (config R u ρ t x) := by
  rw [array,Fin.prod_univ_add,probes,monic]
  simp only [marks, config, Fin.append_left, Fin.append_right, seed, place_leg, zero_add,
    map_smul]
  simp only [MvPolynomial.smul_eq_C_mul, Finset.prod_mul_distrib, Fin.prod_const, map_pow, mul_assoc]

theorem probes_clean (S : Scene hν s T W κ M δ m X U K Λ) (hr : Ready ρ t) (hu : Valid u)
    (hb : b.compact) (hf : ∀ x ∈ tsupport (weight b), Free₀ (128*R) x) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ x ∈ tsupport (weight b),
      probes Δ W R u ρ t e * monic b.l x ∈ Clean (beyond R) := by
  let L := config R u ρ t '' tsupport (weight b)
  have hL : IsCompact L := (weight_compact hb).image (config_continuous R u ρ t)
  have hgood : ∀ z ∈ L, Free₀ R z := by
    rintro _ ⟨x,hx,rfl⟩
    exact config_free S.size hr hu (hf x hx)
  obtain ⟨d,hd,ha⟩ := apart_compact hL hgood
  obtain ⟨_,_,hh⟩ := seed_price S.raw S.probe S.cluster S.templates hd
  filter_upwards [Ioo_mem_nhdsGT (half_pos hd)] with e he x hx
  rw [probes_monic]
  have hv := ha _ (Set.mem_image_of_mem _ hx)
  have hap : Apart R (config R u ρ t x) (fun _ => d)
      (fun j => seed Δ W e (marks u b j)) :=
    ⟨fun _ => hd,fun _ => (hh e he.1 (by linarith only [he.2]) _).1,hv.1,hv.2⟩
  exact Submodule.smul_mem _ _ hap.member

theorem compare_carrier (c : Carrier hν m X U K Λ) {Z : Table} {K' : ℝ} {L : Table →ₗ[ℝ] ℝ}
    (c' : Carrier hν (enlarge m) (fun k => X k * m.read hν Z k) U K' L)
    {Y : Table} (hy : Y ∈ Clean (beyond (128*R))) (hz : Z * Y ∈ Clean (beyond R)) :
    L Y = Λ (Z * Y) := by
  refine tendsto_nhds_unique_of_eventuallyEq (c'.limit _ hy) (c.limit _ hz) (.of_forall fun k => ?_)
  unfold sampled
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Mesh.read,enlarge,sample_mul,Pi.mul_apply,mul_assoc]

theorem separate_free {ι : Type} {A : Planar.Stress.Multiple.Expansion.Window.Table ι}
    (hsep : Separate A) (ha : A.compact) (j : ι) (hR : 0 < R) (hρ : 8192 < ρ)
    (hout : ∀ k y, y ∈ tsupport ⇑((A.term j).f k) → ρ*R/2 < radius y)
    (x : Config 2 (A.term j).n) (hx : x ∈ tsupport (weight (A.term j))) :
    Free₀ (128*R) x := by
  have hh := weight_support (ha j) hx
  refine ⟨fun i k he => ?_,fun k => ?_⟩
  · by_contra hn
    exact Set.disjoint_left.mp (hsep j i k hn) (hh i) (he.symm ▸ hh k)
  · show 10*(128*R) < ‖x k‖
    have h₁ : ρ*R/2 < 2 * ‖x k‖ := (hout k _ (hh k)).trans_le (Collision.Ring.radius_le_two_norm _)
    have h₂ : 8192 * R < ρ * R := mul_lt_mul_of_pos_right hρ hR
    linarith only [h₁,h₂,hR]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window
end
