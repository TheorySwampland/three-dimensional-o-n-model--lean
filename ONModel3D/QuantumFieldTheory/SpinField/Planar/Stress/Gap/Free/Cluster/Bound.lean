module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cluster.Covariance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Separation.Power

/-!
# Correlation of a small separated group with distant point sources

A simultaneous translation places the group center at the origin. The
number of inner and outer letters fixes the constant. All four radii
can then depend on the positions under consideration.
-/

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
    {n : ℕ → ℕ} {m k : ℕ} {ι E : Type} {ρ : E → ι} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {l : Fin m → Fin 2}
    {x y : E} {a : Fin m → Space} {Δ : ℝ}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

namespace Cluster

open Mesh.Grid (centered)

variable {b : Fin m → ι} {c : Fin k → ι} {v : Config 2 m} {w : Config 2 k}
    {d e R T U B D C : ℝ}

theorem together (hd : 0 < d) (he : 0 < e) (hr : 8*d < R) (hs : 10*R < T)
    (hv : ∀ i, ‖v i‖ < R/2) (hw : ∀ i, 10*(T+e) < ‖w i‖)
    (hi : Spaced v d) (hj : Spaced w e) :
    Function.Injective (Fin.append w v) := by
  refine Fin.append_injective_iff.mpr ⟨hj.inj he, hi.inj hd, ?_⟩
  intro i j hij
  have hh := hw i
  rw [hij] at hh
  linarith [hv j]

theorem remote (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (hC : 0 < C) (hc : Compact.ProductControl ν C)
    (he : 0 < e) (hT : 0 < T) (hw : ∀ i, 10*(T+e) < ‖w i‖) (hj : Spaced w e)
    (hi : Function.Injective (Fin.append w v))
    (hp : ∀ᶠ j in atTop, DependsOn (centered ν (word Y b v j)) (box (size n T j) : Set Site) ∧
      prediction (centered ν (word Y b v j)) (size n T j) ≤ D)
    (hq : Price Y c e B) :
    |covariance H c b w v| ≤ C^(k+1) * (D * B) := by
  let x (j : ℕ) : Fin (k+1) → Site := Fin.cons 0 (grid n w j)
  let q (j : ℕ) : Fin (k+1) → ℕ := Fin.cons (size n T j) (fun _ => size n e j)
  let p : Fin (k+1) → ℝ := Fin.cons T (fun _ => e)
  have hsep : Pairwise fun i j =>
      10*(p i + p j) < dist ((Fin.cons 0 w : Config 2 (k+1)) i)
        ((Fin.cons 0 w : Config 2 (k+1)) j) := by
    exact cons (u := T) (r := fun _ => e) (b := 0) (ζ := w)
      (fun i => by simpa only [dist_zero_left] using hw i) hj
  have hlim : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop
      (𝓝 (Fin.cons 0 w)) := by
    simp only [x, Stencil.position_cons, Tower.position_origin]
    exact Stencil.tendsto_cons tendsto_const_nhds (Compact.representatives (mesh_vanishing.comp hn) w)
  have hqd (i : Fin (k+1)) :
      Tendsto (fun j => (mesh (n j)).val * q j i) atTop (𝓝 (p i)) := by
    cases i using Fin.cases with
    | zero => exact PointSource.fraction_limit hn hT
    | succ j => exact PointSource.fraction_limit hn he
  have ha := Compact.eventually_apartAt (a := mesh ∘ n) (x := x) (q := q) hsep hlim hqd
  have hl := eventually_all.mpr fun i => (Y (c i)).support_fraction he
  refine le_of_tendsto (limit hn hH c b hi).abs ?_
  filter_upwards [hp, hq, ha, hl, (fraction_grows hn he).eventually_ge_atTop 2,
    (fraction_grows hn hT).eventually_ge_atTop 2] with j ⟨hz,hz'⟩ hp' ha' hl' he' ht'
  have hq' (i : Fin (k+1)) : 2 ≤ q j i := by
    cases i using Fin.cases
    · exact ht'
    exact he'
  refine (hc (X := combined ν Y c b v j) hq' ha' ?_ ?_).trans ?_
  · intro i
    cases i using Fin.cases with
    | zero => exact bounded_centered ν (word_bounded ..)
    | succ i => exact (Y (c i)).bounded j
  · intro i
    cases i using Fin.cases with
    | zero => exact hz
    | succ i => exact dependsOn_box_mono (hl' i) ((Y (c i)).support j)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Fin.prod_univ_succ]
  simp only [q, combined, Fin.cons_zero, Fin.cons_succ]
  exact mul_le_mul hz' hp' (Finset.prod_nonneg fun _ _ => prediction_nonneg ..)
    ((prediction_nonneg ..).trans hz')

/-- Centering at any macroscopic point gives a quantitative covariance
bound on the same joint kernel. -/
theorem estimate (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H) (m k : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ {b : Fin m → ι} {c : Fin k → ι} {v : Config 2 m}
      {w : Config 2 k} {d e R T U B : ℝ} (o : Point 2),
      0 < d → 0 < e → 8*d < R → 10*R < T →
      (∀ i, dist (v i) o < R/2) → (∀ i, 10*(T+e) < dist (w i) o) →
      Spaced v d → Spaced w e → Price Y b d U → Price Y c e B →
      |covariance H c b w v| ≤ L * Real.sqrt (R/T) * U * B := by
  obtain ⟨C,hC,hc⟩ := Compact.productControl hν ht
  obtain ⟨D,hD,hp⟩ := center_price hν ht hn Y m
  refine ⟨C^(k+1)*D, by positivity, ?_⟩
  intro b c v w d e R T U B o hd he hr hs hv hw hi hj hb hq
  let v' (i) := v i - o
  let w' (i) := w i - o
  have hv' (i) : ‖v' i‖ < R/2 := by simpa only [v',dist_eq_norm] using hv i
  have hw' (i) : 10*(T+e) < ‖w' i‖ := by simpa only [w',dist_eq_norm] using hw i
  have hi' : Spaced v' d := by simpa only [Spaced,v',dist_sub_right] using hi
  have hj' : Spaced w' e := by simpa only [Spaced,w',dist_sub_right] using hj
  have ha := together hd he hr hs hv' hw' hi' hj'
  have ht' := remote hn hH hC hc he (by linarith : 0 < T) hw' hj' ha
    (hp hd hr hs hv' hi' hb) hq
  rw [← covariance_shift hn hν hH c b ha o] at ht'
  simp only [v', w', sub_add_cancel] at ht'
  exact ht'.trans_eq (by ring)

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading
end
