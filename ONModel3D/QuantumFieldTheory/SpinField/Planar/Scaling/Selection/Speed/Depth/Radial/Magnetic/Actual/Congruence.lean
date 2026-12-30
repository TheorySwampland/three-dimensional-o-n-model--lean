module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Control

/-! Comparison only depends on the target on the visit filter. This
allows a stationary family to be extended outside its selected ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Congruence

open Asymptotics Filter Reference Meet Meet.Reading Meet.Clipping Meet.Trajectory Meet.Posterior

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {B : Reading.Tests A E} {Λ : Exhaustion}
    {l : Filter ℕ} {a a' : ℕ → ℝ} {d : ℕ → ℕ → ℝ}
    {p p' z : ℕ → ℤ → Letters A} {Q : ∀ s i, Sample B (z s i)}
    {b : Base ℕ V (E →L[ℝ] ℝ)} {c : Letter.Pattern A → ℝ}

theorem reports_eq (hp : p =ᶠ[l] p') : reports Λ Q p =ᶠ[l] reports Λ Q p' := by
  filter_upwards [hp] with s hs
  funext i
  rw [reports,reports,hs]

theorem moments (ha : a =ᶠ[l] a') (hp : p =ᶠ[l] p')
    (h : Reports l a (reports Λ Q p) d) : Reports l a' (reports Λ Q p') d := by
  intro L hL k hk
  obtain ⟨u,hu,hb⟩ := h L hL k hk
  refine ⟨u,?_,?_⟩
  · intro δ hδ
    obtain ⟨C,hC,he⟩ := hu δ hδ
    refine ⟨C,hC,?_⟩
    filter_upwards [he,ha] with s hs ht
    simpa only [window,ht] using hs
  filter_upwards [hb,ha,reports_eq (Q := Q) (Λ := Λ) hp] with s hs ht hr
  simpa only [window,ht,hr] using hs

theorem observed (ha : a =ᶠ[l] a') (hp : p =ᶠ[l] p')
    (h : ObservedTable.Control l a Q Λ p c) : ObservedTable.Control l a' Q Λ p' c := by
  obtain ⟨d,hd,hc⟩ := h
  exact ⟨d,moments ha hp hd,hc⟩

private def earlier (ha : a =ᶠ[l] a') (i : Position l a') : Position l a := by
  refine ⟨i.val,?_⟩
  obtain ⟨L,hL,hi⟩ := i.size
  refine ⟨L,hL,?_⟩
  filter_upwards [hi,ha] with s hs he
  rwa [window,he]

private theorem correction_eq {T T' : Tower E} {w : ℕ → ℝ} {C : ℝ}
    (H : T.Control w C) (H' : T'.Control w C) (h : T = T') :
    H.correction = H'.correction := by
  subst T'
  rfl

theorem comparison (ha : a =ᶠ[l] a') (hp : p =ᶠ[l] p')
    (h : Layer.Comparison l a Q Λ b p) : Layer.Comparison l a' Q Λ b p' := by
  obtain ⟨v,d,C,H,hr,hv,ht⟩ := h
  let H' : ∀ s i, (reports Λ Q p' s i).Control (d 2) C := fun s i =>
    ⟨(H s i).weight,(H s i).price,(H s i).finite⟩
  refine ⟨v,d,C,H',moments ha hp hr,?_,?_⟩
  · intro i ε hε
    refine (hv (earlier ha i) ε hε).congr' EventuallyEq.rfl ?_
    filter_upwards [ha] with s hs
    rw [rate,rate,window,window,hs]
  intro i m
  obtain ⟨k,hk,h₀,h₁⟩ := ht (earlier ha i) m
  have he : (fun s => a s ^ m) =ᶠ[l] fun s => a' s ^ m := ha.mono fun _ h => congrArg (· ^ m) h
  refine ⟨k,hk,h₀.congr' EventuallyEq.rfl he,h₁.congr' ?_ he⟩
  filter_upwards [reports_eq (Q := Q) (Λ := Λ) hp] with s hs
  have hc : corrected b.law H s = corrected b.law H' s := by
    funext j
    exact congrArg (b.law s j + ·) (correction_eq (H s j) (H' s j) (congrFun hs j))
  rw [hc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Congruence
end
