module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Reading.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! # Mixed prediction with one radius per occurrence of a label -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading

open Filter MeasureTheory
open Critical NonGaussian Scaling QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {m : ℕ} {ι E : Type} {ρ : E → ι} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {l : Fin m → Fin 2}
    {x y : E} {a : Fin m → Space} {Δ : ℝ}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

private theorem comparison (u v : Point 2) :
    dist (point u) (point v) ≤ 2 * dist u v := by
  rw [dist_eq_norm,dist_eq_norm]
  have he : point u - point v = point (u-v) := rfl
  rw [he]
  simpa [point,Critical.Interaction.radius,EuclideanSpace.norm_eq] using
    Collision.Ring.radius_le_two_norm (u-v)

private theorem cons {u : ℝ} {r : Fin m → ℝ} {b : Point 2} {ζ : Config 2 m}
    (hh : ∀ i, 10 * (u + r i) < dist b (ζ i))
    (ht : Pairwise fun i j => 10 * (r i + r j) < dist (ζ i) (ζ j)) :
    Pairwise fun i j : Fin (m+1) =>
      10 * ((Fin.cons u r : Fin (m+1) → ℝ) i + (Fin.cons u r : Fin (m+1) → ℝ) j) <
        dist ((Fin.cons b ζ : Config 2 (m+1)) i) ((Fin.cons b ζ : Config 2 (m+1)) j) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j => simpa only [Fin.cons_zero,Fin.cons_succ] using hh j
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      rw [Fin.cons_succ, Fin.cons_succ, Fin.cons_zero, Fin.cons_zero, add_comm,dist_comm]
      exact hh i
    | succ j =>
      simp only [Fin.cons_succ]
      exact ht (fun he => hij (congrArg Fin.succ he))

def radii (u v : ℝ) (r : Fin m → ℝ) : Fin (m+2) → ℝ :=
  Fin.cons u (Fin.cons v r)

private theorem apart {u v : ℝ} {r : Fin m → ℝ}
    (huv : 20*(u+v) < 1) (hu : ∀ i, 20*(u + r i) < ‖a i‖)
    (hv : ∀ i, 20*(v + r i) < dist (a i) (basis 2))
    (hr : ∀ i j, i ≠ j → 20*(r i + r j) < dist (a i) (a j)) :
    Pairwise fun i j => 10 * (radii u v r i + radii u v r j) <
      dist (place (WithLp.ofLp ∘ a) i) (place (WithLp.ofLp ∘ a) j) := by
  unfold radii place
  refine cons ?_ (cons ?_ ?_)
  · intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      have ht := comparison 0 (PointSource.image (1/2))
      rw [point_image,show point 0 = 0 from rfl,dist_zero_left,Tier.basis_unit] at ht
      linarith only [ht,huv]
    | succ i =>
      simp only [Fin.cons_succ,Function.comp_apply]
      have ht := comparison 0 (a i).ofLp
      rw [show point 0 = 0 from rfl,show point (a i).ofLp = a i from rfl,dist_zero_left] at ht
      linarith only [ht,hu i]
  · intro i
    simp only [Function.comp_apply]
    have ht := comparison (PointSource.image (1/2)) (a i).ofLp
    rw [point_image,show point (a i).ofLp = a i from rfl, dist_comm (basis 2)] at ht
    linarith only [ht,hv i]
  · intro i j hij
    simp only [Function.comp_apply]
    have ht : dist (a i) (a j) ≤ 2 * dist (a i).ofLp (a j).ofLp :=
      comparison (a i).ofLp (a j).ofLp
    linarith only [ht,hr i j hij]

private theorem all_radii {P : ℝ → Prop} {u v : ℝ} {r : Fin m → ℝ}
    (hu : P u) (hv : P v) (hr : ∀ i, P (r i)) : ∀ i, P (radii u v r i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact hu
  | succ i =>
    cases i using Fin.cases with
    | zero => exact hv
    | succ i => exact hr i

/-- Both primary degrees and every magnetic degree retain their own
radii, including repeated labels in distinct positions. -/
theorem separation (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hx : (Y (ρ x)).Degree 3) (hy : (Y (ρ y)).Degree 3) (l : Fin m → Fin 2) :
    ∃ R A : ℝ, 0 < R ∧ 0 < A ∧ ∀ (u v : ℝ) (r : Fin m → ℝ) (a : Fin m → Space),
      0 < u → u < R → 0 < v → v < R → (∀ i, 0 < r i ∧ r i < R) →
      20*(u+v) < 1 → (∀ i, 20*(u + r i) < ‖a i‖) →
      (∀ i, 20*(v + r i) < dist (a i) (basis 2)) →
      (∀ i j, i ≠ j → 20*(r i + r j) < dist (a i) (a j)) →
      |correl H ρ σ l x y a| ≤ A * u ^ (-(3:ℝ)) * v ^ (-(3:ℝ)) * ∏ i, r i ^ (-Δ) := by
  obtain ⟨B,r₀,hB,hr₀,hx'⟩ := hx.power
  obtain ⟨D,r₁,hD,hr₁,hy'⟩ := hy.power
  obtain ⟨C,hC,hc⟩ := Compact.productControl hν ht
  obtain ⟨L,hL,hs⟩ := PointSource.spin_power hν hS h ht
  let R := min r₀ r₁
  let f := labels ρ σ l x y
  let q := radii 3 3 (fun _ : Fin m => Δ)
  let b := radii B D (fun _ : Fin m => L)
  have hp : ∀ i, ((Y ∘ f) i).Power (q i) (b i) R := by
    intro i
    cases i using Fin.cases with
    | zero => exact fun u hu hu' => hx' u hu (hu'.trans_le (min_le_left ..))
    | succ i =>
      cases i using Fin.cases with
      | zero => exact fun u hu hu' => hy' u hu (hu'.trans_le (min_le_right ..))
      | succ i =>
        change (Y (σ (l i))).Power Δ L R
        unfold PointSource.Power
        rw [hσ]
        exact hs hn (l i) R
  refine ⟨R,C^(m+2) * B * D * L^m,lt_min hr₀ hr₁,by positivity,?_⟩
  intro u v r a hu hu' hv hv' hr huv ha hb hd
  have he := (hH.restrict f).power (p := q) (A := b) (R := fun _ => R)
    hc hC hn hp id
    (all_radii (P := fun s => 0 < s) hu hv (fun i => (hr i).1))
    (all_radii (P := fun s => s < R) hu' hv' (fun i => (hr i).2))
    (apart huv ha hb hd)
  refine he.trans_eq ?_
  simp only [q,b,radii,id_eq,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading
end
