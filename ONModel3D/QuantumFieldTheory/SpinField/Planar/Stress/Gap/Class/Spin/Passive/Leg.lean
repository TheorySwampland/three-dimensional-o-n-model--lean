module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Passive.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Passive.Fade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Passive.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Center

/-!
# Realizing a homogeneous charge on one magnetic leg

The center can be chosen independently of the other spin and the
distant tensor. On every sufficiently small sphere the charge has
the same value, so this value survives the diagonal choice of radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.Passive

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tower
open WardFlux.Single (Killing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p t : ℝ}
    {n : ℕ → ℕ} {m k : ℕ} {ι : Type} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {κ : Fin 3 × Fin 3 → ι}
    {θ : ι → ι} {i : ι} {V : Point 2 → Point 2} {g : Point 2 → ℝ}
    {A : Point 2 → Tensor} {y : Config 2 m}

variable {q : Point 2} {x : Config 2 2}

theorem clear_leg (hx : Function.Injective (Fin.cons q x))
    (ht : 0 < t) (hs : ∀ a, 2*t < ‖x a - q‖) (u : Point 2) (hu : u ∈ Visitor.unitShell) :
    Function.Injective (Fin.cons (q + t • u) (Fin.cons q x)) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,hx⟩
  rintro ⟨a,ha⟩
  obtain ⟨hl,hh⟩ := Flux.shell_bounds ht hu
  cases a using Fin.cases with
  | zero =>
    rw [Fin.cons_zero,eq_comm,add_eq_left] at ha
    rw [ha,norm_zero] at hl
    linarith
  | succ a =>
    have he := hs a
    rw [Fin.cons_succ] at ha
    rw [ha,add_sub_cancel_left] at he
    exact he.not_ge hh

theorem moving_charge (hn : Tendsto n atTop atTop) (hj : PointSource.Joint ν Y H)
    (he : Charge.Empty H κ) (hV : ContDiff ℝ ∞ V) (hK : Killing V)
    (hv : ∀ r : ℝ, 0 < r → ∀ w, V (r • w) = r^k • V w)
    (hx : Function.Injective (Fin.cons q x)) (hg : Charge.Isolates (Fin.cons q x) 0 g)
    (a : ι) (l : Fin 2 → ι) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Tendsto (fun j => measureLeg ν Y l q x j
      (Flux.F Y a κ (Charge.weight V Visitor.cutoff) k t j)) atTop
        (𝓝 (Charge.charge H κ (Fin.cons a l) (Fin.cons q x) (fun u => V (u-q)) g)) := by
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a, 2*t < ‖x a - q‖ := by
    have ht₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine eventually_all.mpr fun a => (ht₀.const_mul 2).eventually_lt_const ?_
    rw [mul_zero,norm_pos_iff,sub_ne_zero]
    exact fun he => (Fin.cons_injective_iff.mp hx).1 ⟨a,he⟩
  have hA := (Charge.weight_continuous hV.continuous).continuousOn (s := Visitor.unitShell)
  have ha := mesh_vanishing.comp hn
  filter_upwards [self_mem_nhdsWithin,hs] with t ht hfar
  have ht' : 0 < t := ht
  rw [he.atPoint hj a l hx hV hK hv ht'
    (fun j => (hfar j).trans_le (Collision.norm_le_radius _)) hg]
  exact Flux.center_limit hn hj ht' hA k a κ l (β := id) tendsto_id
    (z := fun j => Stencil.site (mesh (n j)) q)
    (x := fun j => Stencil.site (mesh (n j)) ∘ x)
    (Stencil.tendsto_site (a := mesh ∘ n) ha tendsto_const_nhds)
    (Compact.representatives ha x) (clear_leg hx ht' hfar)

theorem leg (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hj : PointSource.Joint ν Y H)
    (hσ : ∀ a, (Y (σ a)).X = (PointSource.spin z n a).X)
    (hθ : ∀ a j, (Y (θ a)).X j = Tower.flip ((Y a).X j))
    (hd : ∀ a, (Y (κ a)).Degree 3)
    (hi : ∀ a, (Y (κ a)).Invisible ν (magneticTests z)) (he : Charge.Empty H κ)
    (hV : ContDiff ℝ ∞ V) (hK : Killing V)
    (hv : ∀ r : ℝ, 0 < r → ∀ w, V (r • w) = r^k • V w)
    (hx : Function.Injective (Fin.cons q x)) (hg : Charge.Isolates (Fin.cons q x) 0 g)
    (c d : Fin 2) (i : ι) :
    Represents ν z Δ (Y i)
      (Charge.charge H κ ![σ c,σ d,i] (Fin.cons q x) (fun u => V (u-q)) g) := by
  obtain ⟨C,hC,hspin⟩ := PointSource.spin_power hν hS h ht
  have hc : (Y (σ c)).Degree Δ := by
    rw [PointSource.Degree,hσ]
    exact (hspin hn c _).degree hC zero_lt_one
  obtain ⟨B,R,hb⟩ := bound_of_cross hν ht hn hj hθ hc hd he hV hK hv
  have hA := (Charge.weight_continuous hV.continuous).continuousOn (s := Visitor.unitShell)
  exact hb.represents hν ht hn (sub_le_self _ (Nat.cast_nonneg _))
    (fades_spin hν hS h hn hj hσ hi c hA k) (hσ d) hx
    (moving_charge hn hj he hV hK hv hx hg (σ c) ![σ d,i])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.Passive
end
