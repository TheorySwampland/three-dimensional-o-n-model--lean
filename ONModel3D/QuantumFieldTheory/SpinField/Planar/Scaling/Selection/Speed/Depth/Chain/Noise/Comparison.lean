module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Noise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Shift

/-! Repeated sensor rows transfer the local free-square bound to the children
under the parent law and control the masked update's private noise. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical MeasureTheory Filter StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root.Block (width tile center mem_move_box)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart (Repeated)
open Recovery.Layer.Band.Tree (child combine one)
open Thermal.Exclusion.Wall.Prediction (Pin)
open UniqueCFT.Report (Law)

private theorem distance_origin_local {A : Type} [Fintype A] {l : ℕ}
    (P Q : Sensor A 0 l) : DependsOn (P.distance Q 0) (box l : Set Site) := by
  intro σ τ h
  have ht : (tile 0 l 0 : Set Site) = (box l : Set Site) := by
    ext x
    change x ∈ tile 0 l 0 ↔ x ∈ box l
    rw [tile, center, smul_zero, zero_add, mem_move_box, sub_zero, ← mem_box_norm]
  have he : Set.EqOn σ τ (tile 0 l 0 : Set Site) := ht ▸ h
  unfold Sensor.distance
  exact Finset.sum_congr rfl fun a _ =>
    congrArg abs (congrArg₂ (· - ·) (P.support 0 a he) (Q.support 0 a he))

theorem child_distance_square {A : Type} [Fintype A] {l m : ℕ} {H : ℝ} {i : Site}
    {P Q : Sensor A 0 l} (hH : 0 < H) (hp : Pin H) (hm : 1 ≤ m) (hi : i ∈ box m)
    (hP : Repeated l P.read) (hQ : Repeated l Q.read) :
    (∫ σ, (P.distance Q i σ)^2 ∂(freeCube (reference (combine m l))).toMeasure) ≤
      H * ∫ σ, (P.distance Q 0 σ)^2 ∂(freeCube (reference l)).toMeasure := by
  have htest := P.distance_test Q 0
  have hb : IsBoundedObservable (P.distance Q 0) := ⟨htest.1, 2, htest.2⟩
  simp_rw [hP.distance hQ i]
  exact child_square hH hp hm hi hb (distance_origin_local P Q)

theorem masked_noise {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {H Δ t ε : ℝ} (hH : 0 < H) (hp : Pin H)
    (ψ : RealTest) (f : I → RealTest) (e : Tag.Gain) (R : Tag.Vector I → Law A)
    (freq : ℝ) (g : J → RealTest) (hΔ : Δ < 3/4)
    (hR : ∀ a x, AnalyticAt ℝ (fun y => (R y).mass a) x) (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, let z := (width m : ℝ)^Δ
      ∀ {l : ℕ} {P Q : Sensor (A × Tag.Bits) 0 l} {d : ℝ},
        Tag.Aligned l P.read → Tag.Aligned l Q.read →
        Repeated l P.read → Repeated l Q.read →
        (∫ σ, (P.distance Q 0 σ)^2 ∂(freeCube (reference l)).toMeasure) ≤ d^2 →
        let π := freeCube (reference (combine m l))
        let D := Normalize.table J t (Tag.channel e R freq)
        let K := Restart.Mask.update ψ f R e freq g m z t
        (∫ σ, ((one P m K).output.distance (one Q m K).output 0 σ)^2 ∂π.toMeasure) ≤
          2 * (∫ σ, Draw.variation (D (Restart.Mask.vector ψ f g m z P 0 σ))
            (D (Restart.Mask.vector ψ f g m z Q 0 σ))^2 ∂π.toMeasure) + ε * d^2 := by
  have hc (a) : ContDiff ℝ 2 (fun x => (Tag.channel e R freq x).mass a) :=
    AnalyticOnNhd.contDiff (fun x _ => Tag.channel_analytic e R freq hR a x)
  obtain ⟨L,hL,h⟩ := Normalize.regular J ht hc
  have hu (a) : Noise.Control (fun x => (Normalize.table J t (Tag.channel e R freq) x).mass a) L :=
    ⟨hL,(h a).1,(h a).2⟩
  obtain ⟨W,hw⟩ := Stair.weights (Tag.menu ψ f) g
  let η := ε / (H + 1)
  have hden : 0 < H + 1 := add_pos hH one_pos
  have hη : 0 < η := div_pos hε hden
  have hrate : η * H ≤ ε :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq
      (div_mul_cancel₀ _ hden.ne')
  filter_upwards [noise hΔ hu W hη, eventually_ge_atTop (1 : ℕ)] with m hstep hm
  intro z l P Q d hP hQ hrP hrQ hd
  let w := Restart.Mask.coefficient m (Tag.menu ψ f) g
  have hbnd (k) (i) (hi : i ∈ box m) : |w k i| ≤ W / (width m : ℝ)^3 := by
    refine (show |w k i| ≤ |Stair.coefficient m (Tag.menu ψ f) g k i| from ?_).trans (hw m k i hi)
    unfold w Restart.Mask.coefficient Restart.Mask.weight
    split
    · rw [abs_zero]
      exact abs_nonneg _
    · exact le_rfl
  let d' := Real.sqrt (H * d^2)
  have hd' : d'^2 = H * d^2 := Real.sq_sqrt (mul_nonneg hH.le (sq_nonneg _))
  have hchild (u : ↥(box m)) :
      (∫ σ, (P.distance Q (child m 0 u) σ)^2
        ∂(freeCube (reference (combine m l))).toMeasure) ≤ d'^2 := by
    rw [hd', show child m 0 u = u.val by simp only [child, smul_zero, zero_add]]
    exact (child_distance_square hH hp hm u.property hrP hrQ).trans
      (mul_le_mul_of_nonneg_left hd hH.le)
  have hn := hstep (d := d') hbnd hP.vector.continuous hQ.vector.continuous
    hP.marker hQ.marker hchild (Stair.color J Prod.snd)
  refine hn.trans (add_le_add le_rfl ?_)
  rw [hd', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hrate (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
