module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position

/-! Prediction is continuous when finitely many spin sites move by vanishing physical distances inside the wall and have distinct limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian Filter Network
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg prediction_smul
  prediction_add_le)
open Stress.Fixed.Construction (boxWord dist_position_le)
open Stress.Fixed.Gap.Compact (ApartAt)
open Equator.Rigid (axialUnit)
open scoped Topology Classical

variable {a : ℕ → Spacing} {d : ℕ → ℕ} {R : ℝ}
    {n : ℕ} {x : Config 2 n} {y : ℕ → Fin n → Site}
    {r : Fin n → ℝ} {q : ℕ → Fin n → ℕ}

open Stress.Fixed (coordinate_bounded)
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open Mobius.Table (Mesh position_sub)
open MeasureTheory Finset

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {θ : ℝ} {u : ℕ → ℕ} {X Y : ℕ → Fin n → Observable}

theorem interior_word (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    {m : Mesh ν S p Q R} (hR : 0 < R) (l : Fin n → Fin 2) (hx : Function.Injective x)
    (hi : ∀ i, ‖x i‖ < R) {z : ℕ → Fin n → Site}
    (hz : ∀ i, Tendsto (fun k => position (m.spacing k) (z k i)) atTop (𝓝 (x i)))
    (hy : ∀ i, Tendsto (fun k => position (m.spacing k) (y k i)) atTop (𝓝 (x i))) :
    Tendsto (fun k => prediction
      (spinWord (axialUnit hν) (m.spacing k) l (z k) -
       spinWord (axialUnit hν) (m.spacing k) l (y k)) (m.radius k)) atTop (𝓝 0) := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨_,m.vanishing,m.law⟩
  obtain ⟨t,ht,hi',hp'⟩ := radii hx hi
  let e (k : ℕ) := Thermal.Reheat.distance (m.spacing k) t
  have he : Tendsto (fun k => (m.spacing k).val * (e k : ℝ)) atTop (𝓝 t) :=
    Thermal.Reheat.distance_limit m.vanishing ht
  have he' : ∀ᶠ k in atTop, 0 < e k :=
    (Thermal.Reheat.distance_top m.vanishing ht).eventually_gt_atTop 0
  have hs := separated (q := fun k _ => e k) (r := fun _ => t) hy (fun _ => he) hp'
  have hc := contained (q := fun k _ => e k) (r := fun _ => t) m.vanishing hy
    (fun _ => he) m.scale hi'
  let d (k : ℕ) (i : Fin n) := z k i - y k i
  have hd (i) : Tendsto (fun k => position (m.spacing k) (d k i)) atTop (𝓝 0) := by
    simpa only [d,position_sub,sub_self] using (hz i).sub (hy i)
  have h₀ : Tendsto (fun k => position (m.spacing k) 0) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun k => ?_
    funext j
    simp [position]
  have hf : ∀ᶠ k in atTop, ∀ i, d k i ∈ (box (e k) : Set Site) := by
    refine eventually_all.mpr fun i => ?_
    have hm := (hd i).norm
    rw [norm_zero] at hm
    filter_upwards [hm.eventually_lt he ht] with k hk
    have hnorm : ‖position (m.spacing k) (d k i)‖ = (m.spacing k).val * ‖d k i‖ :=
      norm_sample_site _ _
    rw [hnorm] at hk
    exact mem_box_norm.mpr (le_of_mul_le_mul_left hk.le (m.spacing k).property)
  let w k := (axialUnit hν (m.spacing k)).val
  let X (k : ℕ) (i : Fin n) : Observable := fun σ => w k * (σ (d k i)).val (l i)
  let Y (k : ℕ) (i : Fin n) : Observable := fun σ => w k * (σ 0).val (l i)
  obtain ⟨K,_,hK⟩ := Eliminate.Sample.leg hν hS hp hQ ht
  have h₁ (k) : spinWord (axialUnit hν) (m.spacing k) l (z k) = boxWord (y k) (X k) := by
    funext σ
    refine Finset.prod_congr rfl fun i _ => ?_
    change w k * (σ (z k i)).val (l i) = w k * (σ (y k i + (z k i - y k i))).val (l i)
    rw [add_sub_cancel]
  have h₂ (k) : spinWord (axialUnit hν) (m.spacing k) l (y k) = boxWord (y k) (Y k) := by
    funext σ
    refine Finset.prod_congr rfl fun i _ => ?_
    change w k * (σ (y k i)).val (l i) = w k * (σ (y k i + 0)).val (l i)
    rw [add_zero]
  simp only [h₁,h₂]
  refine replace (K := K) (u := e) (fun k i => (coordinate_bounded _ _).smul _)
    (fun k i => (coordinate_bounded _ _).smul _) ?_ ?_ ?_
  · filter_upwards [hf,he',hs,m.positive hR,hc] with k hf' he'' hs' hpos hc'
    refine ⟨fun i σ τ hστ => ?_,fun i σ τ hστ => ?_,hs',he'',hpos,hc'⟩
    · exact congrArg (fun r : Spin 2 => w k * r.val (l i)) (hστ _ (hf' i))
    exact congrArg (fun r : Spin 2 => w k * r.val (l i))
      (hστ 0 (mem_box_norm.mpr (by simp)))
  · exact (hK m.vanishing m.law he).mono fun _ hk i => hk (l i)
  intro i
  refine (Eliminate.Origin.Point.move hν hS hp hQ m.vanishing m.law ht he
    (u := fun k => d k i) (v := fun _ => 0) (hd i) h₀ (l i)).congr fun k => ?_
  exact congrArg (fun f => prediction f (e k)) (funext fun _ => mul_sub ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
