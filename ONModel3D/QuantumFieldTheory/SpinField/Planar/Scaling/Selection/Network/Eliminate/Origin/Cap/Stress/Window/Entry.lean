module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Prepend

/-! Integration over the compact magnetic support preserves the symmetry,
trace and continuity of each extra stress insertion. -/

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

open Thermal.Exclusion.Delete.Exterior.Shell (Entry region)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (chart)
open Planar.Stress (Tensor)

variable {ι : Type} [Fintype ι] {D : Planar.Stress.Multiple.Expansion.Window.Table ι}
    {y : Point 2}

def clear (R : ℝ) (u : Slots) (ρ t : ℝ) (b : Block) (q : Point 2 × Config 2 b.n) : Prop :=
  Free₀ R (Fin.cons (R • q.1) (config R u ρ t q.2))

theorem clear_open (R : ℝ) (u : Slots) (ρ t : ℝ) (b : Block) :
    IsOpen {q | clear R u ρ t b q} :=
  (free_open R (u.length+b.n+1)).preimage (cons_continuous
    ((continuous_fst : Continuous fun q : Point 2 × Config 2 b.n => q.1).const_smul R) ((config_continuous R u ρ t).comp continuous_snd))

theorem clear_nearby (hb : b.compact)
    (hy : ∀ x ∈ tsupport (weight b), clear R u ρ t b (y,x)) :
    ∀ᶠ z in 𝓝 y, ∀ x ∈ tsupport (weight b), clear R u ρ t b (z,x) := by
  obtain ⟨L,_,hl,hs⟩ :=
    Flux.tube (weight_compact hb).isCompact (clear_open R u ρ t b) (x := y) hy
  filter_upwards [hl] with z hz x hx
  exact hs (a := (z,x)) ⟨hz,hx⟩

def density (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table)
    (R : ℝ) (u : Slots) (ρ t : ℝ) (b : Block) (a d : Fin 3) (q : Point 2 × Config 2 b.n) : ℝ :=
  weight b q.2 * (R^3)^u.length *
    (R^3 * tensorAt Λ Δ W (marks u b) (config R u ρ t q.2) (R • q.1) a d)

theorem density_continuous (S : Scene hν s T W κ M δ m X U K Λ) (a d : Fin 3)
    (q : Point 2 × Config 2 b.n) (hq : clear R u ρ t b q) :
    ContinuousAt (density Λ Δ W R u ρ t b a d) q := by
  have hc : Continuous (fun q : Point 2 × Config 2 b.n =>
      (config R u ρ t q.2, R • q.1)) :=
    ((config_continuous _ _ _ _).comp continuous_snd).prodMk ((continuous_fst : Continuous fun q : Point 2 × Config 2 b.n => q.1).const_smul R)
  have ht := S.tensor_continuous (marks u b) hq
  have h := (continuousAt_pi.mp (continuousAt_pi.mp ht a) d).comp (x := q) hc.continuousAt
  exact ((((weight_continuous b).comp continuous_snd).continuousAt.mul continuousAt_const).mul
    (continuousAt_const.mul h))

def entry (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table)
    (R : ℝ) (u : Slots) (ρ t : ℝ) (b : Block) (y : Point 2) : Tensor :=
  Matrix.of fun a d => ∫ x in tsupport (weight b), density Λ Δ W R u ρ t b a d (y,x)

theorem entry_continuous (S : Scene hν s T W κ M δ m X U K Λ)
    (hb : b.compact) (hy : ∀ x ∈ tsupport (weight b), clear R u ρ t b (y,x)) :
    ContinuousAt (entry Λ Δ W R u ρ t b) y := by
  refine continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun d => ?_
  exact Flux.integral_continuous (weight_compact hb).isCompact (clear_open R u ρ t b) hy
    (density_continuous S a d)

theorem entry_symmetric (S : Scene hν s T W κ M δ m X U K Λ)
    (hy : ∀ x ∈ tsupport (weight b), clear R u ρ t b (y,x)) :
    (entry Λ Δ W R u ρ t b y).IsSymm := by
  ext a d
  change (∫ x in tsupport (weight b), density Λ Δ W R u ρ t b d a (y,x)) =
    ∫ x in tsupport (weight b), density Λ Δ W R u ρ t b a d (y,x)
  refine setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun x hx => ?_
  have h := S.tensor_symmetric (marks u b) (hy x hx)
  exact congrArg (fun v : ℝ => weight b x * (R^3)^u.length * (R^3 * v))
    (congrFun (congrFun h a) d)

theorem entry_trace (S : Scene hν s T W κ M δ m X U K Λ)
    (hb : b.compact) (hy : ∀ x ∈ tsupport (weight b), clear R u ρ t b (y,x)) :
    (entry Λ Δ W R u ρ t b y).trace = 0 := by
  let f (a : Fin 3) (x : Config 2 b.n) := density Λ Δ W R u ρ t b a a (y,x)
  have hi (a : Fin 3) : IntegrableOn (f a) (tsupport (weight b)) := by
    refine ContinuousOn.integrableOn_compact (weight_compact hb).isCompact fun x hx => ?_
    exact ((density_continuous S a a (y,x) (hy x hx)).comp
      (f := fun x => (y,x)) (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  change (∑ a, ∫ x in tsupport (weight b), f a x) = 0
  rw [← integral_finsetSum _ fun a _ => hi a]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  have ht := S.tensor_trace (marks u b) (hy x hx)
  change (∑ a, tensorAt Λ Δ W (marks u b) (config R u ρ t x) (R • y) a a) = 0 at ht
  simp only [f, density, ← Finset.mul_sum, ht, mul_zero]

theorem entry_eq (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table)
    (R : ℝ) (u : Slots) (ρ t : ℝ) (b : Block) (y : Point 2) (a d : Fin 3) :
    entry Λ Δ W R u ρ t b y a d = ∫ x, weight b x * (R^3)^u.length *
      (R^3 * tensorAt Λ Δ W (marks u b) (config R u ρ t x) (R • y) a d) := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  simp only [density, image_eq_zero_of_notMem_tsupport hx, zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window
end
