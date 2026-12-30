module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Quarter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Slide.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Point.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Cone.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row

/-! Exact lattice values at a quarter turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Angular

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation Stress.Fixed.Construction.Mesh.Rotation.Angular

section

variable {β : ℝ}

open NonGaussian (betaChi)
open QFTInfra.Foundation
open Real (exp)
open Grid (Law)

namespace Frame
open Stress.Fixed.Construction.Mesh.Rotation.Angular.Frame

variable {ν : Grid.Law} {R A N γ η w C : ℝ} {t j : Fin 3} {n : ℕ} (P : Frame ν R A t j)

theorem sample_norm (hν : Row β ν) (ha : 0 < A)
    {z : ℂ} (hr : Cone.Range 3 R γ η z) (l : Fin n → Fin 2)
    (X : Fin n → Position) (e : Equiv.Perm (Fin n))
    (hg : ∀ i k : Fin n, i < k →
      Cone.Gap γ η z (X (e k) t-X (e i) t) (X (e k) j-X (e i) j)
        (X (e k) P.third-X (e i) P.third)) :
    ‖P.sample l X z (List.ofFn e)‖ ≤ Cone.leg A γ η z.im ^ n := by
  have hb := (Cone.Magnetic.chain_le P.magnetic) hν ha P.cut hr l
    (p := List.ofFn e) (t := fun i k => X k t-X i t)
    (x := fun i k => X k j-X i j) (y := fun i k => X k P.third-X i P.third)
    (List.pairwise_ofFn.mpr (fun i k hik => hg i k hik))
  rw [List.length_ofFn] at hb
  exact hb

theorem table_bound (hν : Row β ν) (ha : 0 < A)
    (hr : Cone.Range 3 R γ η 0) (he : 4*R^(-(1/8:ℝ)) ≤ γ*η)
    (l : Fin n → Fin 2) (X : Config 2 n) (e : Equiv.Perm (Fin n))
    (hs : ∀ i k : Fin n, i < k → γ*η ≤ X (e k) t - X (e i) t)
    (hw : 0 ≤ w) (hn : 2000 ≤ N) (hR : exp (N^200) ≤ R)
    {z : Fin n × Fin 3 → ℂ} (hz : ∀ i, ‖z i - (X i.1 i.2:ℂ)‖ ≤ R^(-(1/5:ℝ))) :
    ‖P.table l e w z‖ ≤ w * Cone.leg A γ η 0 ^ n := by
  rw [table, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  refine mul_le_mul_of_nonneg_left ?_ hw
  have hq := (Frame.sample_norm P) hν ha hr l (fun i k => z (i,k)) e
    (fun i k hi => Seam.disk_gap hn hR he (X := fun a => z (e i,a))
      (Y := fun a => z (e k,a)) (x := X (e i)) (y := X (e k)) j P.third
      (hs i k hi) (fun a => hz (e i,a)) (fun a => hz (e k,a)))
  rw [Complex.zero_im] at hq
  exact hq

end Frame

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Angular
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Seam

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation Stress.Fixed.Construction.Mesh.Rotation.Seam

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {t j : Fin 3} {n : ℕ}

theorem samples_quarter {ν : Grid.Law} (hν : Row β ν)
    (R w : ℝ) (l : Fin n → Fin 2) (t j : Fin 3) (p : Fin n × Fin 3 → ℤ) :
    samples ν R w l (quarterAction t j p) = samples ν R w l p := by
  let ε (i : Fin 3) : ℤ := if i = j then -1 else 1
  have hε (i : Fin 3) : ε i = 1 ∨ ε i = -1 := by unfold ε; split <;> simp
  have hm := hν.reflected.cubic (Equiv.swap t j) ε hε
  have hi := integral_map hm.aemeasurable
    (continuous_spinProduct l (fun i k => p (i,k))).aestronglyMeasurable
  rw [hm.map_eq] at hi
  have he (i : Fin n) : (fun k => quarterAction t j p (i,k)) =
      signedPermutation (Equiv.swap t j) ε (fun k => p (i,k)) := by
    funext k
    simp only [quarterAction, signedPermutation, ε]
    split <;> simp
  unfold samples spinMoment
  simp only [he]
  rw [hi]
  rfl

end

section

variable {β : ℝ}

open Critical NonGaussian QFTInfra.Foundation Harmonic

variable {t j : Fin 3} {n : ℕ} {ν : Grid.Law} {N R w : ℝ} {l : Fin n → Fin 2}

theorem Fits.reindex (hν : Row β ν)
    {x : Fin n × Fin 3 → ℝ} {v : ℂ}
    (hF : Seam.Fits N R (quarterAction t j x) (samples ν R w l) v) :
    Seam.Fits N R x (samples ν R w l) v := by
  obtain ⟨g,hg,he,hb,hl⟩ := hF
  refine ⟨fun z => g (quarterAction t j z), hg.comp (quarter_holo _ _), ?_, ?_, ?_⟩
  · have h : quarterAction t j (fun i => (x i:ℂ)) = fun i => (quarterAction (K := ℝ) t j x i:ℂ) := by
      funext i
      simp only [quarterAction]
      split <;> simp
    exact (congrArg g h).trans he
  · intro z hz
    apply hb
    intro i
    have h := hz (i.1,Equiv.swap t j i.2)
    simp only [quarterAction]
    split
    · rw [Complex.ofReal_neg, neg_sub_neg, norm_sub_rev]
      exact h
    exact h
  intro p hp
  have hl' := hl (quarterAction t j p) (by
    intro i
    have h := hp (i.1,Equiv.swap t j i.2)
    simp only [quarterAction]
    split
    · rw [Int.cast_neg, neg_div, neg_sub_neg, abs_sub_comm]
      exact h
    exact h)
  have hs : quarterAction t j (fun i => (p i:ℂ)/R) =
      fun i => (quarterAction (K := ℤ) t j p i:ℂ)/R := by
    funext i
    simp only [quarterAction]
    split
    · rw [Int.cast_neg, neg_div]
    rfl
  rw [samples_quarter hν] at hl'
  rw [← hs] at hl'
  exact hl'

theorem Fits.quarter {h : t ≠ j} {x : Config 2 n} {v : ℂ}
    (hν : Row β ν) {a : ℝ} (k : ℤ)
    (hF : Seam.Fits N R (targets h x (a+k*period)) (samples ν R w l) v) :
    Seam.Fits N R (targets h x a) (samples ν R w l) v := by
  induction k using Int.induction_on with
  | zero => simpa using hF
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, start_turn] at hF
    exact ih (Fits.reindex hν hF)
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc, end_turn] at hF
    exact ih (Fits.reindex hν hF)

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Seam
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Angular

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation Stress.Fixed.Construction.Mesh.Rotation.Angular

section

variable {β : ℝ}

open QFTInfra.Foundation
open NonGaussian (betaChi)
open Grid (Law)
open Shear (gamma slide)
open Real (exp)

variable {N A R η b : ℝ} {ν : Grid.Law} {t j k : Fin 3} {n d : ℕ}

theorem slideChart_le (P : Frames ν R A) (hν : Row β ν)
    (hn : 2000 ≤ N) (hr : exp (N^200) ≤ R) (hA : 0 < A) (ha : A ≤ N)
    (hd : (d:ℝ) ≤ N) (l : Fin (2*d) → Fin 2) {x : Config 2 (2*d)}
    (hx : Test N t j x η) (hη : cutoff R ≤ η) (hb : |b| ≤ N^16)
    {z : ℂ} (hz : ‖z‖ < 4) :
    ‖slideChart P hx.axis l x b η z‖ ≤ exp (1000*N^17) := by
  have hp := hA.trans_le ha
  have hγ : 0 < Shear.gamma N := by unfold Shear.gamma; positivity
  have hb' : |b| ≤ 4*N^16 := by linarith only [hb,abs_nonneg b]
  have h₁ := (Seam.coordinate_range hn hr hη hx.unit).2 (b * Complex.I)
    (by simpa only [Complex.mul_I_im,Complex.ofReal_re] using hb')
  have hsep := separated_of_gap hx.gap hx.regular hγ.le
  have htime := mul_pos hγ hx.pos
  have h₂ := (Frame.sample_norm (P t j hx.axis)) hν hA h₁ l (sliding t j x z) (axisOrder t x)
    (fun i m him => by
      have hu := time_apart hsep him
      have h₃ := slide_gap (u := x (axisOrder t x m) - x (axisOrder t x i))
        hx.axis (P t j hx.axis).second.symm hz (htime.le.trans hu) hu b
      rw [← Seam.moved_sub] at h₃
      exact h₃)
  rw [Complex.mul_I_im, Complex.ofReal_re] at h₂
  have hnm : (((2*d:ℕ)):ℝ) ≤ 2*N := by push_cast; linarith only [hd]
  have hw : 0 ≤ Angular.weight d η := pow_nonneg hx.pos.le _
  rw [slideChart, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_left h₂ hw).trans ?_
  rw [show Angular.weight d η = η^(16*(2*d)) by rw [Angular.weight, show 32*d=16*(2*d) by omega]]
  exact leg_disk hn hA ha hx.pos hx.unit hb' hnm

end

section

variable {β : ℝ}

open QFTInfra.Foundation
open NonGaussian (betaChi)
open Grid (Law)
open Shear (gamma slide)
open Real (exp)

variable {N A R η b : ℝ} {ν : Grid.Law} {t j k : Fin 3} {n d : ℕ}

theorem slides_of_frame (P : Frames ν R A) (hν : Row β ν)
    (hn : 2000 ≤ N) (hr : exp (N^200) ≤ R) (hA : 0 < A) (ha : A ≤ N) :
    Slides (signal P) R N 1000 where
  thin _ _ _ _ _ l _ _ _ hb hx ht := thin_signal P hν hn hr hb l hx ht.le
  disk d _ hd t j l x b η hb hx ht := by
    have hη : cutoff R ≤ η := by linarith only [ht,hx.pos]
    refine ⟨slideChart P hx.axis l x b η, (slideChart_holo _ _ _ _ _ _).differentiableOn,
      ?_, fun a _ => slideChart_real _ _ _ _ _ _ a⟩
    intro z hz
    exact slideChart_le P hν hn hr hA ha hd l hx hη hb
      (by simpa only [Metric.mem_ball,dist_zero_right] using hz)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Angular
end
