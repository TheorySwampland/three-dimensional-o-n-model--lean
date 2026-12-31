module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Probe

/-! A single exchange handles the three interior terms. It keeps
the already observed wall, so even in the tilted trial the raw
posterior can be used against every permitted exterior product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open scoped Classical ENNReal ProbabilityTheory

variable {W : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {Λ : Finset Site} {D F : Evidence W} {w v : Weight Λ W}
    {x y : Pattern 2 Λ × W}

open Frontier (Layout Bounded Boundary inside prediction alarm bounded_alarm)

variable {T : Type} {i : T} {P : T → Probe Λ W} {L : Layout T}
    {θ : ℝ} {C : T → Finset (Finset T)}
    [MeasurableSpace.CountableOrCountablyGenerated (Pattern 2 Λ × W) (Pattern 2 Λ × W)]

def three (P : T → Probe Λ W) (θ : ℝ) (C : T → Finset (Finset T)) (i : T)
    (x : Draw Λ W) :=
  let Z := survey P θ C
  (Z.first i x,Z.second i x,alarm (C i) Z.hit x)

theorem boundary [IsProbabilityMeasure w.law]
    (ho : ∀ j, L.apart i j → (P j).wall.Adds D)
    (hu : ∀ j, L.apart i j → (P j).fixed.Adds D)
    (ht : ∀ x, ∃ t : Exchange Λ W,
      t.Trades w (P i).ref D (P i).wall x x (three P θ C i)) :
    Boundary (survey P θ C) L w.law i (D.outside Λ) ((P i).ref.posterior (P i).wall) := by
  refine ⟨fun j hj => Evidence.uses.mpr fun x y h => (P j).hit_eq θ ((ho j hj).same h),
    fun j hj f hf => Evidence.uses.mpr fun x y h => hf x y ((hu j hj).same h),?_⟩
  intro g hg hm
  let Z := survey P θ C
  let K := (P i).ref.posterior (P i).wall
  have hj (j) : Bounded (Z.hit j) := (P j).bounded_hit θ
  have h₁ : Bounded (Z.first i) := (P i).bounded_first
  have h₂ : Bounded (Z.second i) := second_bounded P θ C hj i
  have h₃ : Bounded (alarm (Z.choices i) Z.hit) := bounded_alarm hj _
  have hp (x) : prediction Z i K x * g x =
      ((∫ y, Z.first i y ∂K x) * g x + (∫ y, Z.second i y ∂K x) * g x) +
      (∫ y, alarm (Z.choices i) Z.hit y ∂K x) * g x := by
    have hi : Integrable (fun y => Z.first i y + Z.second i y) (K x) :=
      (h₁.integrable _).add (h₂.integrable _)
    unfold prediction inside
    rw [integral_add hi (h₃.integrable _),integral_add (h₁.integrable _) (h₂.integrable _),
      add_mul,add_mul]
  have h₁' := ((h₁.average K).mul hg).integrable w.law
  have h₂' := ((h₂.average K).mul hg).integrable w.law
  have h₃' := ((h₃.average K).mul hg).integrable w.law
  have hu₁ := (h₁.mul hg).integrable w.law
  have hu₂ := (h₂.mul hg).integrable w.law
  have hu₃ := (h₃.mul hg).integrable w.law
  change Integrable (fun x => prediction Z i K x * g x) w.law ∧
    (∫ x, prediction Z i K x * g x ∂w.law) = ∫ x, inside Z i x * g x ∂w.law
  simp_rw [hp]
  refine ⟨(h₁'.fun_add h₂').add h₃',?_⟩
  simp only [inside,add_mul]
  rw [integral_add (h₁'.fun_add h₂') h₃',integral_add h₁' h₂',
    integral_add (hu₁.fun_add hu₂) hu₃,integral_add hu₁ hu₂]
  have he (f) (hf : Bounded f) (hr : Frontier.Reads (three P θ C i) f) :
      (∫ x, (∫ y, f y ∂K x) * g x ∂w.law) = ∫ x, f x*g x ∂w.law := by
    refine transfer hf hg hm ?_
    intro x
    obtain ⟨_,hs⟩ := ht x
    exact hs.equal hf hr
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (he _ h₁ fun _ _ h => congrArg Prod.fst h)
      (he _ h₂ fun _ _ h => congrArg (fun x => x.2.1) h))
    (he _ h₃ fun _ _ h => congrArg (fun x => x.2.2) h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
