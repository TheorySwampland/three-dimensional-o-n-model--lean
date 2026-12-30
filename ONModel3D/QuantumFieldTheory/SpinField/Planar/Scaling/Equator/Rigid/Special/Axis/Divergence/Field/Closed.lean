module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Parts
import Mathlib.Tactic.Abel

/-! A symmetric tensor which is orthogonal to all strains of divergence free
streams has a closed divergence. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open MeasureTheory Filter QFTInfra.Foundation Critical
open Recovery.Plane (future)
open Stress (strain)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity velocity_apply)
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : Point 2 → Fin 3 → Fin 3 → E}

theorem future_open : IsOpen (future : Set (Point 2)) := isOpen_lt continuous_const (continuous_apply 0)

/-- The component of the divergence. -/
private def flow (T : Point 2 → Fin 3 → Fin 3 → E) (j : Fin 3) (x : Point 2) : E :=
  ∑ i, fderiv ℝ (fun x => T x i j) x (Pi.single i 1)

private theorem flow_smooth (hT : ∀ i j, ContDiffOn ℝ ∞ (fun x => T x i j) future) (j : Fin 3) :
    ContDiffOn ℝ ∞ (flow T j) future :=
  ContDiffOn.sum fun i _ => ((hT i j).fderiv_of_isOpen future_open (by simp)).clm_apply contDiffOn_const

private theorem velocity_places {P : Potential} (hP : ∀ i j, HasCompactSupport ⇑(P i j)) (i : Fin 3) :
    tsupport ⇑(velocity P i) ⊆ places P := by
  refine closure_minimal (fun x hx => ?_) (places_compact hP).isClosed
  by_contra h
  refine hx ?_
  have h₁ (i j : Fin 3) : fderiv ℝ (P i j) x = 0 :=
    fderiv_of_notMem_tsupport ℝ fun hx => h (Set.mem_iUnion₂.mpr ⟨i,j,hx⟩)
  rw [velocity_apply]
  simp only [h₁,zero_apply,sub_self,Finset.sum_const_zero]

private theorem velocity_flow (hsym : ∀ x i j, T x i j = T x j i)
    (hT : ∀ i j, ContDiffOn ℝ ∞ (fun x => T x i j) future) {P : Potential}
    (hP : ∀ i j, HasCompactSupport ⇑(P i j)) (hPf : places P ⊆ future) :
    (∫ x, ∑ i, ∑ j, strain (velocity P) x i j • T x i j) = -∑ j, ∫ x, velocity P j x • flow T j x := by
  have hc (j : Fin 3) : HasCompactSupport ⇑(velocity P j) :=
    (places_compact hP).of_isClosed_subset (isClosed_tsupport _) (velocity_places hP j)
  have hs (j : Fin 3) := (velocity_places hP j).trans hPf
  have hsm (j : Fin 3) : ContDiff ℝ ∞ ⇑(velocity P j) := (velocity P j).smooth ⊤
  have hdc (i j : Fin 3) : Continuous fun x => fderiv ℝ (velocity P j) x (Pi.single i 1) :=
    ((hsm j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hi (i j k l : Fin 3) : Integrable fun x => fderiv ℝ (velocity P j) x (Pi.single i 1) • T x k l :=
    integrable_places (hc j) (hs j) (hdc i j)
      (fun x hx => by rw [fderiv_of_notMem_tsupport ℝ hx,zero_apply]) (hT k l).continuousOn
  have hd (i j : Fin 3) : Integrable fun x => velocity P j x • fderiv ℝ (fun x => T x i j) x (Pi.single i 1) :=
    integrable_places (hc j) (hs j) (hsm j).continuous (fun x hx => image_eq_zero_of_notMem_tsupport hx)
      (((hT i j).continuousOn_fderiv_of_isOpen future_open (by simp)).clm_apply continuousOn_const)
  let c (i j : Fin 3) := ∫ x, fderiv ℝ (velocity P j) x (Pi.single i 1) • T x i j
  have h₁ : (∫ x, ∑ i, ∑ j, strain (velocity P) x i j • T x i j) = ∑ i, ∑ j, (1/2:ℝ) • (c i j + c j i) := by
    have he (x : Point 2) (i j : Fin 3) : strain (velocity P) x i j • T x i j =
        (1/2:ℝ) • (fderiv ℝ (velocity P j) x (Pi.single i 1) • T x i j +
          fderiv ℝ (velocity P i) x (Pi.single j 1) • T x j i) := by
      rw [hsym x j i,← add_smul,smul_smul]
      congr 1
      simp only [strain,Matrix.of_apply]
      ring
    have hij (i j : Fin 3) : Integrable fun x => (1/2:ℝ) •
        (fderiv ℝ (velocity P j) x (Pi.single i 1) • T x i j +
          fderiv ℝ (velocity P i) x (Pi.single j 1) • T x j i) :=
      ((hi i j i j).add (hi j i j i)).smul (1/2:ℝ)
    simp only [he]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hij i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul,integral_add (hi i j i j) (hi j i j i)]
  have h₂ : ∑ i, ∑ j, (1/2:ℝ) • (c i j + c j i) = ∑ i, ∑ j, c i j := by
    simp only [smul_add,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => (1/2:ℝ) • c j i)]
    simp only [← Finset.sum_add_distrib,← add_smul]
    norm_num
  rw [h₁,h₂,Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [flow,Finset.smul_sum]
  rw [integral_finsetSum _ fun i _ => hd i j,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => integral_parts (hsm j) (hc j) (hs j) future_open (hT i j) _

/-- The potential with one component. -/
private def lone (φ : RealTest) (a b : Fin 3) : Potential := fun i j => if i = a ∧ j = b then φ else 0

private theorem lone_support (φ : RealTest) (a b i j : Fin 3) :
    tsupport ⇑(lone φ a b i j) ⊆ tsupport ⇑φ := by
  unfold lone
  split_ifs
  · exact subset_rfl
  · rw [show ⇑(0 : RealTest) = fun _ => 0 from rfl,tsupport_fun_zero]
    exact Set.empty_subset _

/-- The one-form of the divergence is closed. -/
theorem divergence_closed [CompleteSpace E] (hsym : ∀ x i j, T x i j = T x j i)
    (hT : ∀ i j, ContDiffOn ℝ ∞ (fun x => T x i j) future)
    (hW : ∀ P : Potential, (∀ i j, HasCompactSupport ⇑(P i j)) → places P ⊆ future →
      (∫ x, ∑ i, ∑ j, strain (velocity P) x i j • T x i j) = 0) {x : Point 2} (hx : x ∈ future) (a b : Fin 3) :
    fderiv ℝ (fun x => divergence T x (Pi.single a 1)) x (Pi.single b 1) =
      fderiv ℝ (fun x => divergence T x (Pi.single b 1)) x (Pi.single a 1) := by
  have hflow (j : Fin 3) : (fun x => divergence T x (Pi.single j 1)) =ᶠ[𝓝 x] flow T j := by
    filter_upwards [future_open.mem_nhds hx] with y hy
    rw [divergence_eq fun i l => ((hT i l).contDiffAt (future_open.mem_nhds hy)).differentiableAt (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j (fun l _ hl => by rw [Pi.single_eq_of_ne hl,zero_smul]) (by simp),
      Pi.single_eq_same,one_smul]
  rw [(hflow a).fderiv_eq,(hflow b).fderiv_eq]
  let D (i l : Fin 3) (x : Point 2) := fderiv ℝ (flow T i) x (Pi.single l 1)
  have hD (i l : Fin 3) : ContinuousOn (D i l) future :=
    ((flow_smooth hT i).continuousOn_fderiv_of_isOpen future_open (by simp)).clm_apply continuousOn_const
  refine sub_eq_zero.mp (zero_of_tests future_open ((hD a b).sub (hD b a)) (fun φ hφ hc hs => ?_) hx)
  let Φ : RealTest := hc.toSchwartzMap hφ
  let P := lone Φ a b
  have hP (i j) : HasCompactSupport ⇑(P i j) :=
    IsCompact.of_isClosed_subset hc (isClosed_tsupport _) (lone_support Φ a b i j)
  have hPf : places P ⊆ future := Set.iUnion₂_subset fun i j => (lone_support Φ a b i j).trans hs
  have h₀ := hW P hP hPf
  rw [velocity_flow hsym hT hP hPf,neg_eq_zero] at h₀
  have hPs (i j : Fin 3) := (lone_support Φ a b i j).trans hs
  have hdi (i j l m : Fin 3) : Integrable fun x => fderiv ℝ (P i j) x (Pi.single l 1) • flow T m x :=
    integrable_places (hP i j) (hPs i j)
      ((((P i j).smooth ⊤).continuous_fderiv (by simp)).clm_apply continuous_const)
      (fun x hx => by rw [fderiv_of_notMem_tsupport ℝ hx,zero_apply]) (flow_smooth hT m).continuousOn
  have hpart (i j l m : Fin 3) : (∫ x, fderiv ℝ (P i j) x (Pi.single l 1) • flow T m x) =
      -∫ x, P i j x • D m l x :=
    integral_parts ((P i j).smooth ⊤) (hP i j) (hPs i j) future_open (flow_smooth hT m) _
  have hone (G : Fin 3 → Fin 3 → Point 2 → E) : ∑ i, ∑ l, ∫ x, P i l x • G i l x = ∫ x, φ x • G a b x := by
    have hz {i l : Fin 3} (h : ¬(i = a ∧ l = b)) : (∫ x, P i l x • G i l x) = 0 := by
      have h₁ : P i l = 0 := ite_eq_right h
      simp only [h₁,zero_apply,zero_smul,integral_zero]
    rw [Finset.sum_eq_single a (fun i _ hi => Finset.sum_eq_zero fun l _ => hz fun h => hi h.1) (by simp),
      Finset.sum_eq_single b (fun l _ hl => hz fun h => hl h.2) (by simp)]
    have h₁ : P a b = Φ := ite_eq_left ⟨rfl,rfl⟩
    rw [h₁]
    rfl
  have hvel (i : Fin 3) : (∫ x, velocity P i x • flow T i x) =
      ∑ l, ((∫ x, P l i x • D i l x) - ∫ x, P i l x • D i l x) := by
    simp only [velocity_apply,Finset.sum_smul,sub_smul]
    have hsub (l : Fin 3) : Integrable fun x => fderiv ℝ (P i l) x (Pi.single l 1) • flow T i x -
        fderiv ℝ (P l i) x (Pi.single l 1) • flow T i x := (hdi i l l i).sub (hdi l i l i)
    rw [integral_finsetSum _ fun l _ => hsub l]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_sub (hdi i l l i) (hdi l i l i),hpart,hpart]
    abel
  simp only [hvel,Finset.sum_sub_distrib] at h₀
  rw [Finset.sum_comm (f := fun i l => ∫ x, P l i x • D i l x),hone (fun l i => D i l),hone D] at h₀
  have hφi (i l : Fin 3) : Integrable fun x => φ x • D i l x :=
    integrable_places hc hs hφ.continuous (fun x hx => image_eq_zero_of_notMem_tsupport hx) (hD i l)
  change (∫ x, φ x • (D a b x - D b a x)) = 0
  simp only [smul_sub]
  rw [integral_sub (hφi a b) (hφi b a)]
  exact (sub_eq_zero.mpr (sub_eq_zero.mp h₀).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
