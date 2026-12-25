module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone.Graph
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Limit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Lattice

/-! The two consequences of nonvanishing in the cone for a boundary state, by
passage from the dyadic tori: the logarithm of the source function is concave
in pairs of causal directions at every real source, and the moments along a
causal direction are coefficients of a limit of real-rooted polynomials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone

open Filter MeasureTheory
open StatisticalMechanics.LeeYang (projection signal mean)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang (splitClosure)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt (reading rayleigh_causal factors)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation (tags)
open LayerBridge.Capacity (exchange exchange_eq_torus)
open Duration (push tendsto_observe)
open Threshold (BoundaryState)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

section
variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {f g : Site →₀ ℝ}

omit [Fintype T] in
theorem push_abs (p : Site →+ T) (h : ∀ x, |g x| ≤ f x) (t : T) : |push p g t| ≤ push p f t := by
  have hs (w : Site →₀ ℝ) (hw : w.support ⊆ f.support) :
      push p w t = ∑ x ∈ f.support, if p x = t then w x else 0 :=
    Finsupp.sum_of_support_subset w hw _ fun x _ => by simp
  have hg : g.support ⊆ f.support := fun x hx => by
    rw [Finsupp.mem_support_iff] at hx ⊢
    exact fun h0 => hx (abs_nonpos_iff.mp ((h x).trans_eq h0))
  rw [hs g hg,hs f subset_rfl]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  split
  · exact h x
  · exact abs_zero.le

theorem projection_push (p : Site →+ T) (i : Fin N) (f : Site →₀ ℝ) (η : PeriodicConfig N T) :
    projection (push p f) i η = field i f (extendPeriod p η) := by
  simp only [projection,push,field,Finsupp.sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single_of_mem (p x) (Finset.mem_univ _) fun t _ ht => by
    rw [ite_eq_right ht.symm,zero_mul],ite_eq_left rfl]
  rfl

omit [DecidableEq T] in
theorem integral_torus (β : ℝ) (p : Site →+ T) {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    (∫ σ, F σ ∂(torusState N β p).toMeasure) =
      mean (exchange Prod.fst (torusTarget p) fun _ => β) (fun η => F (extendPeriod p η)) := by
  rw [torusState,integral_periodLaw p _ hF,integral_torusLaw]
  simp only [mean,StatisticalMechanics.LeeYang.partition,exchange_eq_torus]
  rfl

end

/-- The value of the direction with the windows `f` and `g`. -/
def line (i j : Fin N) (f g : Site →₀ ℝ) (σ : SpinConfiguration N) : ℂ :=
  -Complex.I * (field i f σ : ℂ) + (field j g σ : ℂ)

theorem continuous_line (i j : Fin N) (f g : Site →₀ ℝ) : Continuous (line i j f g) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_field i f))).add
    (Complex.continuous_ofReal.comp (continuous_field j g))

theorem signal_push {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (hij : i ≠ j)
    (p : Site →+ T) (f g : Site →₀ ℝ) (η : PeriodicConfig N T) :
    signal i (direct i j (push p f) (push p g)) η = line i j f g (extendPeriod p η) := by
  rw [signal_direct hij,projection_push,projection_push,line]

section
variable (h : BoundaryState β ν) (hij : i ≠ j)
include h hij

/-- The moments along a causal direction. -/
theorem line_mem {f g : Site →₀ ℝ} (hg : ∀ x, |g x| ≤ f x) :
    (fun n => (∫ σ, (line i j f g σ ^ n).re ∂ν.toMeasure) / n.factorial) ∈ splitClosure := by
  have hc (n : ℕ) : Continuous fun σ : SpinConfiguration N => (line i j f g σ ^ n).re :=
    Complex.continuous_re.comp ((continuous_line i j f g).pow n)
  refine isClosed_closure.mem_of_tendsto (b := atTop) (tendsto_pi_nhds.mpr fun n =>
    (tendsto_observe h (hc n)).div_const (n.factorial:ℝ)) (.of_forall fun k => ?_)
  have hm := coefficient_mem (Product.admits_exchange (N := N) i Prod.fst
    (torusTarget (dyadicProjection k)) (J := fun _ => β) fun _ => h.pos.le)
    (direct_causal hij (push_abs (dyadicProjection k) hg))
  simp only [signal_push hij] at hm
  simp only [integral_torus β (dyadicProjection k) (hc _)]
  exact hm

/-- The comparison of two causal directions at a real source. -/
theorem line_rayleigh {f g f' g' : Site →₀ ℝ} (hg : ∀ x, |g x| ≤ f x) (hg' : ∀ x, |g' x| ≤ f' x)
    (a b : Site →₀ ℝ) :
    (∫ σ, (line i j f g σ * line i j f' g' σ * Complex.exp (line i j a b σ)).re ∂ν.toMeasure) *
        (∫ σ, (Complex.exp (line i j a b σ)).re ∂ν.toMeasure) ≤
      (∫ σ, (line i j f' g' σ * Complex.exp (line i j a b σ)).re ∂ν.toMeasure) *
        ∫ σ, (line i j f g σ * Complex.exp (line i j a b σ)).re ∂ν.toMeasure := by
  have he := (continuous_line i j a b).cexp
  have c1 : Continuous fun σ : SpinConfiguration N =>
      (line i j f g σ * line i j f' g' σ * Complex.exp (line i j a b σ)).re := Complex.continuous_re.comp
    (((continuous_line i j f g).mul (continuous_line i j f' g')).mul he)
  have c2 : Continuous fun σ : SpinConfiguration N => (Complex.exp (line i j a b σ)).re :=
    Complex.continuous_re.comp he
  have c3 : Continuous fun σ : SpinConfiguration N =>
      (line i j f' g' σ * Complex.exp (line i j a b σ)).re := Complex.continuous_re.comp ((continuous_line i j f' g').mul he)
  have c4 : Continuous fun σ : SpinConfiguration N =>
      (line i j f g σ * Complex.exp (line i j a b σ)).re := Complex.continuous_re.comp ((continuous_line i j f g).mul he)
  refine le_of_tendsto_of_tendsto' ((tendsto_observe h c1).mul (tendsto_observe h c2))
    ((tendsto_observe h c3).mul (tendsto_observe h c4)) fun k => ?_
  have hm := rayleigh_causal (l := []) (k := []) (Product.admits_exchange (N := N) i Prod.fst
    (torusTarget (dyadicProjection k)) (J := fun _ => β) fun _ => h.pos.le)
    (direct_none i j (push (dyadicProjection k) a) (push (dyadicProjection k) b))
    (direct_causal hij (push_abs (dyadicProjection k) hg))
    (direct_causal hij (push_abs (dyadicProjection k) hg')) (by simp) (by simp)
  simp only [reading,factors,tags,List.map_nil,List.prod_nil,List.map_cons,List.prod_cons,mul_one,
    one_mul,signal_push hij] at hm
  simp only [integral_torus β (dyadicProjection k) c1,integral_torus β (dyadicProjection k) c2,
    integral_torus β (dyadicProjection k) c3,integral_torus β (dyadicProjection k) c4]
  exact hm

end

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Cone
end
