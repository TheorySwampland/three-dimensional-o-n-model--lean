module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Potential
import Mathlib.Tactic.Positivity

/-! Two distinct physical laws are compared on the second one. The
likelihood changes are all made on finite words. The decay rate in
the box radius is independent of the input distance weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative

open Finset Filter MeasureTheory NonGaussian Reference
open Meet.Reading (project positive record)
open Meet.Taylor (table loss direction)
open Real (log exp)
open Interior (sharp)
open Recovery.Letter (Word)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {k m n a J : ℕ} {d D δ κ : ℝ}
    {f g : ∀ r, Word A r → ℝ}

open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor)

def Seen (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (p : Letters A) : Prop :=
  ∃ L, ∃ P : Sensor A 0 L, (∀ j (v : Word A j), P.mass ν v = entries p (box j) v) ∧
    ∀ j ≥ 4, P.Small j (domain j) η

theorem physical {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∀ κ : ℝ, ∀ hκ : 0 < κ, ∀ k : ℕ, 0 < k →
    ∀ d > (0:ℝ), ∀ D > (0:ℝ), ∃ B > (0:ℝ), ∃ b : ℕ, ∃ c > (0:ℝ),
    ∀ J a : ℕ, 0 < J → ∃ C > (0:ℝ), ∃ e : ℕ,
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p q : Letters A} (_ : Lower p κ) (hq : Lower q κ)
      (hP : Homogeneous p) (hQ : Homogeneous q) {m n : ℕ} {δ : ℝ}
      {f g : ∀ r, Word A r → ℝ},
      Seen ν η p → Seen ν η q → 3*m ≤ 2*n → 4 ≤ n →
      Potential hP f → Decays p (2*k) d D f → Potential hQ g → Decays q (2*k) d D g →
      distance (2*J) a p q ≤ δ → δ ≤ 1 →
      Meet.Mixing.second q (box n \ box m) (wall p q m n f g) ≤ B*(1+(n:ℝ))^b ∧
      (table q (positive hq hκ) (box n)).mean (fun x =>
        |direction p q (box n) x - wall p q m n f g (project sdiff_subset x) -
          energy (variation p q f g) n x|^k) ≤ C*(1+(n:ℝ))^e*(δ^J + exp (-(c*n))) := by
  obtain ⟨η,hη,h⟩ := potential_weight hν
  refine ⟨η,hη,?_⟩
  intro κ hκ k hk d hd D hD
  obtain ⟨B,hB,b,M,hM,c,hc,hw⟩ := h κ hκ k hk d hd D hD
  refine ⟨4+6*B+1,by positivity,b,c,hc,?_⟩
  intro J a hJ
  obtain ⟨C,hC,e,hc'⟩ := cost_bound hD hB hM κ c k J a b
  refine ⟨C,hC,e,?_⟩
  intro A _ _ _ p q hp hq hP hQ m n δ f g hv hv' hm hn hpf hf hqg hg hδ hδ'
  obtain ⟨_,P,ha,hs⟩ := hv
  obtain ⟨_,Q,ha',hs'⟩ := hv'
  obtain ⟨h₁,h₂⟩ := hw hp hP P ha hs hm hn f hpf hf
  obtain ⟨h₃,h₄⟩ := hw hq hQ Q ha' hs' hm hn g hqg hg
  exact ⟨wall_bound (positive hp hκ) (positive hq hκ) hk hB h₁ h₃,
    (compare hκ hp hq hP hQ hd hf hk hJ hδ (g := g) h₁ h₂ h₄).trans
      (hc' n ((distance_nonneg (2*J) a p q).trans hδ) hδ')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative
end
