module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Bulk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Tail
import Mathlib.Tactic.Linarith

/-! Separate physical work into the measured force on a finite annulus,
the distant even channel and the common near-spin contact. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical NonGaussian QFTInfra.Foundation Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate
open Discrete (Raw moment vector)
open Thermal.Dose.Transport (magnet)
open Trace (Motion)

variable {ν : Mesh.Grid.Law}

private theorem triangle {x y z u A B C : ℝ}
    (ha : |x| ≤ A) (hb : |y| ≤ B) (hc : |z-u| ≤ C) :
    |x+y-z+u| ≤ A+B+C := by
  rw [show x+y-z+u = x+y-(z-u) by ring]
  exact (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ha hb)) hc)

theorem estimate (hν : IsFreeBoundaryState betaChi ν) :
    ∃ b : Rates, ∀ {m : ℕ} {U : Raw} {E : ℝ} (a : Spacing),
      1 ≤ m → a.val * (64*m:ℕ) ≤ 1 → 0 ≤ E → CubicTensor U →
      (∀ i j, IsScalarProbe (fun ω => U ω i j)) →
      (∀ i j, DependsOn (fun ω => U ω i j) (box m : Set Site)) →
      (∀ i j, prediction (fun ω => U ω i j) m ≤ E / (m:ℝ)^3) →
      ∃ c : ℝ, ∀ {R w : ℕ} {K Y : ℝ}, 0 ≤ Y → Mesh.Local ν U w K →
      (∀ ω, (U ω).IsSymm) →
      (∀ i j, DependsOn (fun ω => U ω i j) (box R : Set Site)) →
      (∀ i j, (∫ ω, U ω i j ∂ν.toMeasure) = 0) →
      (∀ i j, prediction (fun ω => U ω i j) R ≤ E/(R:ℝ)^3) →
      (∀ j, IsBoundedObservable (vector a U j)) →
      (∀ j, DependsOn (vector a U j) (box m : Set Site)) →
      (∀ j, prediction (vector a U j) m ≤ Y) →
      ∀ {n d H M r h l : ℕ} {X : ℝ} (k : Fin n → Fin 2) (x : Fin n → Site) (q : Motion),
      0 ≤ X → Room a x d H M r m h l R b.B X →
      |Special.reading ν q a U H M r k x + c * marked ν q a k x| ≤
        budget b n E Y X (a.val*(64*R:ℕ)) (a.val*l) ((l:ℝ)/R) (4096*m/h)
          (magnet ν h) (magnet ν m) := by
  obtain ⟨B,D,κ,hB,hD,hκ,hnear⟩ := contact hν
  obtain ⟨ε,C,P,hε,hC,hP,hfar⟩ := far hν
  obtain ⟨F,G,hF,hG,hbulk⟩ := bulk_bound hν
  let b : Rates := ⟨B,D,κ,ε,C,P,F,G,hB,hD,hκ,hε,hC,hP,hF,hG⟩
  refine ⟨b,?_⟩
  intro m U E a hm ha hE hU₀ hop hu hp
  obtain ⟨c,hc⟩ := hnear a hm ha hE hU₀ hop hu hp
  refine ⟨c,?_⟩
  intro R w K Y hY hU hsym hsup hzero hpred hv hd hf n d H M r h l X k x q hX p
  have hh := p.inner
  have ht := p.scale
  have hl := p.large
  have hcent (i) : x i ∈ box (64*R/4) :=
    Discrete.Cover.box_le (by omega) (p.center i)
  have hv' : 1 ≤ a.val * (64*R:ℕ) :=
    p.far.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) a.property.le)
  have hsep (i j) (he : i ≠ j) : 8*(h:ℝ) ≤ ‖x i-x j‖ := by
    rw [← dist_eq_norm]
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ) ≤ 16)
      (Nat.cast_nonneg _)) (p.apart he).le
  rw [split (m := 64*m) hν hU hsym p.layout p.shift (by omega) (by omega) hcent p.outer p.cutoff q a k]
  have h₁ := hbulk k x q a r hh (by omega) p.outer hv' hY hcent p.layout.apart hv hd hf
  have h₂ := hfar k x q a p.fixed p.distance p.large p.far hE hop hsup hzero hpred p.center hsep
  have h₃ := hc k x q hX p.bound p.cost p.apart
  refine (triangle h₁ h₂ h₃).trans_eq ?_
  simp only [budget,b]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
