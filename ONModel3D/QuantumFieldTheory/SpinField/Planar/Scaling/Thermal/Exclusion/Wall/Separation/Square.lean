module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Bounds
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Wall

/-! Uniform small-set estimates for a moving pair on one side of
a lattice plane. The two original insertions and their images only
need the ordinary first prediction in four separated boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Stress.Fixed (IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Construction Stress.Fixed.Construction.Transfer
open StatisticalMechanics.PhaseDiagram.XY (freeState)

variable {ι : Type*} {l : Filter ι} {D : ι → Set Site} {P : ι → Pair}
  {r : ι → ℕ} {B : ℝ}

/-- A physical pair with a common first-prediction radius. The
support is measured at the two original centers. -/
def Separated (P : Pair) (D : Set Site) (r : ℕ) (B : ℝ) : Prop :=
  ∃ (n : Normal) (k : ℤ) (x : Fin 2 → Site) (Y : Fin 2 → Stress.Fixed.Observable),
    D.Finite ∧ D ⊆ {z | k ≤ n.ht z} ∧
    support x Finset.univ r ⊆ {z | n.ht z ≤ k} ∧
    Apart (pack (doubled n k x Finset.univ)) r ∧
    P.source = group Y x Finset.univ ∧
    ∀ j, IsBoundedObservable (Y j) ∧ DependsOn (Y j) (box r : Set Site) ∧
      prediction (Y j) r ≤ B

theorem Dominates.of_boxes (ht : Current.BoundedTwist) (hr : Tendsto r l atTop)
    (hb : 0 < B) (hs : ∀ᶠ i in l, Separated (P i) (D i) (r i) B) :
    Dominates l D (fun _ => vacuum) (fun i => (fieldMeasure (P i)).toMeasure) := by
  let S := (Finset.univ : Finset (Fin 2))
  let N := Fintype.card (S ⊕ S)
  obtain ⟨C,hc,hw⟩ := wall_of_twist free_at_chi ht N
  have hu : 0 < C * ∏ _i : Fin N, B :=
    mul_pos hc (Finset.prod_pos fun _ _ => hb)
  apply of_mirror hu
  filter_upwards [hr.eventually hw,hr.eventually (eventually_gt_atTop 0),hs]
    with i hw' hi hs'
  obtain ⟨n,k,x,Y,hd,hl,hh,hap,he,hy⟩ := hs'
  have hY := fun j => (hy j).1
  have hD := fun j => (hy j).2.1
  have hB := fun j => (hy j).2.2
  have hm := group_local (freeState betaChi) hY hD x S
  refine ⟨_,n,k,finite_support x S (r i),hd,hh,hl,by rw [he]; exact hm.dependsOn,?_⟩
  rw [he]
  change reflect n (freeState betaChi).toMeasure k (group Y x S) (group Y x S) ≤ _
  rw [reflect_group]
  let e := (Fintype.equivFin (S ⊕ S)).symm
  have he' := doubled_estimate (E := fun _ => B) hY hD hB n S
  have hu' := (hw' _ hap).estimate (X := pack (doubledReading n Y S)) free_at_chi hi hap
    (fun j => (he' (e j)).1) (fun j => (he' (e j)).2.1)
  refine (le_abs_self _).trans (hu'.trans (mul_le_mul_of_nonneg_left ?_ hc.le))
  refine Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg ..) fun j _ => ?_
  refine (he' (e j)).2.2.trans ?_
  cases e j <;> exact le_rfl

variable {m b : ℕ} {x : Fin m → Site} {n : Normal} {k : ℤ}

private theorem across (hb : 0 < b)
    (hh : ∀ i, n.ht (x i) + 32 * b ≤ k) (i j : Fin m) :
    16 * (b:ℝ) < dist (x i) (n.mirror k (x j)) := by
  have h := n.bound (x i - n.mirror k (x j))
  rw [map_sub,n.ht_mirror,dist_zero_right,← dist_eq_norm,abs_le] at h
  have hi : 32 * (b:ℤ) < -(n.ht (x i) - (2 * k - n.ht (x j))) := by
    have := hh i
    have := hh j
    omega
  have hr : 32 * (b:ℝ) < -((n.ht (x i) - (2 * k - n.ht (x j)) : ℤ) : ℝ) := by
    exact_mod_cast hi
  linarith only [hr, h.1]

private theorem apart (hb : 0 < b) (ha : Apart x b)
    (hh : ∀ i, n.ht (x i) + 32 * b ≤ k) :
    Apart (pack (doubled n k x Finset.univ)) b := by
  let S := (Finset.univ : Finset (Fin m))
  have hu : Pairwise fun i j : S ⊕ S =>
      16 * (b:ℝ) < dist (doubled n k x S i) (doubled n k x S j) := by
    rintro (i|i) (j|j) hij
    · exact ha (fun he => hij (congrArg Sum.inl (Subtype.ext he)))
    · exact across hb hh i j
    · rw [dist_comm]
      exact across hb hh j i
    · change _ < dist (n.mirror k (x i)) (n.mirror k (x j))
      rw [(n.mirror_isometry k).dist_eq]
      exact ha (fun he => hij (congrArg Sum.inr (Subtype.ext he)))
  intro i j h
  exact hu fun e => h ((Fintype.equivFin (S ⊕ S)).symm.injective e)

theorem separated {p : Pair} {v : Site} {Y : Stress.Fixed.Observable}
    (hb : 0 < b) (hk : (32:ℤ) * b ≤ k) (hv : n.ht v ≤ 0)
    (ha : 16 * (b:ℝ) < ‖v‖) {D : Set Site} (hf : D.Finite)
    (hd : D ⊆ {z | k ≤ n.ht z})
    (hx : DependsOn p.X (box b : Set Site)) (hy : DependsOn Y (box b : Set Site))
    (he : ∀ σ, p.Y σ = Y (StatisticalMechanics.shift v σ))
    (hY : IsBoundedObservable Y) (h₁ : prediction p.X b ≤ B) (h₂ : prediction Y b ≤ B) :
    Separated p D b B := by
  let z : Fin 2 → Site := ![0,v]
  let Z : Fin 2 → Stress.Fixed.Observable := ![⇑p.X,Y]
  have hap : Apart z b := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [z] using ha
    · simpa [z] using ha
    · exact (hij rfl).elim
  have hh (i : Fin 2) : n.ht (z i) ≤ 0 := by
    fin_cases i
    · simp [z]
    exact hv
  have hi (i : Fin 2) : n.ht (z i) + 32 * b ≤ k := by
    have := hh i
    omega
  refine ⟨n,k,z,Z,hf,hd,?_,apart hb hap hi,?_,?_⟩
  · intro w hw
    obtain ⟨i,_,u,hu,rfl⟩ := Set.mem_iUnion₂.mp hw
    change n.ht (z i + u) ≤ k
    rw [map_add]
    have ht := n.bound u
    rw [dist_zero_right] at ht
    have hz : n.ht u ≤ 2 * (b:ℤ) := by
      exact_mod_cast (le_abs_self _).trans
        (ht.trans (mul_le_mul_of_nonneg_left (Critical.mem_box_norm.mp hu) (by norm_num)))
    have := hi i
    omega
  · funext σ
    rw [Pair.source,he,group,Fin.prod_univ_two]
    have hz : QFTInfra.LatticeMaximalCorrelation.translate 0 σ = σ := by
      funext q
      simp [QFTInfra.LatticeMaximalCorrelation.translate]
    exact congrArg (fun τ => p.X τ * Y (StatisticalMechanics.shift v σ)) hz.symm
  intro i
  fin_cases i
  · exact ⟨.of_continuous p.X.continuous,hx,h₁⟩
  exact ⟨hY,hy,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
