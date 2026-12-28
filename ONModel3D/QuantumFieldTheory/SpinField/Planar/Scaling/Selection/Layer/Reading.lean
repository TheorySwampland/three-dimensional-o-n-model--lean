module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Restart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Fixed

/-! The same fixed detector expansion reads all stationary endpoints and the actual next visit after restarting. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer

open Reference Asymptotics Filter Meet
open scoped Classical Topology
open Clipping Detection Green Resolvent Posterior Trajectory Coupling Reading

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : Type} {E V S U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {B : Reading.Tests A E} {l : Filter ℕ} {w J δ : ℕ → ℝ} {n : ℕ → ℕ} {m : ℕ}
    {q : ℕ → ℤ → Letters A} {b : Base ℕ V (E →L[ℝ] ℝ)}
    {P : V →L[ℝ] X} {F : V →L[ℝ] V} {ρ K : ℝ} {T : Potential S U F P ρ K}
    {G : V →L[ℝ] E →L[ℝ] ℝ} {C : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ}
    {u : E →L[ℝ] ℝ}

/-- Input at a second trajectory, before the detector approximation.
The same signed law is used for every degree and test. -/
def Comparison (l : Filter ℕ) (a : ℕ → ℝ)
    (Q : ∀ s i, Sample B (q s i)) (L : Exhaustion)
    (b : Base ℕ V (E →L[ℝ] ℝ)) (p : ℕ → ℤ → Letters A) : Prop :=
  ∃ (v : ℕ → ℤ → V) (d : ℕ → ℕ → ℝ) (c : ℝ)
    (H : ∀ s i, (reports L Q p s i).Control (d 2) c),
    Reports l a (reports L Q p) d ∧
    (∀ i : Position l a, Input l a (fun s => v s (i.val s))) ∧
    b.Taylor l a v (corrected b.law H)

def restartDisplacement (D : Detector A X) (q : ℕ → ℤ → Letters A) (s : ℕ) :=
  D.read (q (s+1) 0) - D.read (q s 0)

theorem exhaustion (L : Exhaustion) (ht : l ≤ atTop) : Tendsto L.box l atTop := by
  refine (tendsto_atTop.2 ?_).mono_left ht
  intro S
  obtain ⟨n,hn⟩ := L.cover S
  exact (eventually_ge_atTop n).mono fun _ hi => hn.trans (L.increase hi)

theorem windows [CompleteSpace V] [FiniteDimensional ℝ X] [CompleteSpace X]
    (Q : ∀ s i, Sample B (q s i)) (L : Exhaustion)
    (h : SplitRight T) (hρ : 0 < ρ) (hq : b.law = laws Q)
    (h₀ : ∀ s i d, baseline (b.posterior s i) d B.one = d B.one)
    (h₁ : ∀ s i k (z : Fin (k+1) → V) d, b.posterior s i (k+1) z d B.one = 0)
    (hu : u B.one = 1)
    (hc : ‖C.comp (remove B.mass u)‖ < 1)
    (D : Detector A X)
    (hD : Separates T.anchor G (C.comp (remove B.mass u)) (B.cylinders.operator D))
    (hδ : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ ∀ i ∈ interval (n s),
      ‖C.comp (remove B.mass u) - (baseline (b.posterior s i)).comp (remove B.mass u)‖ +
        (‖F-first (b.forward s i)‖ + ‖G-feedback (b.posterior s i) (b.law s (i+1))‖) ≤ δ s)
    (hQ : Mild l (fun s i => ‖(Q s i).embed‖))
    (hT : Growth l b.forward) (hU : Growth l b.posterior)
    (hw : PositiveScale l w) (hm : 0 < m)
    (hJ : ∀ᶠ s in l, 0 ≤ J s) (hj : window w =o[l] J)
    (hn : ∀ᶠ s in l, Weight.actual w J s ≤ n s)
    (hd : displacement D q =O[l] w)
    (hr : ∀ N : ℕ, (fun s => D.read (q (s+1) 0) - D.read (q s 1)) =O[l] fun s => w s^N)
    (hv : Comparison l (scale (restartDisplacement D q) w m) Q L b (fun s => q (s+1))) :
    ∃ (r : ℕ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))),
      (∀ i S a, BoundedCoeff l (B.cylinders.words b r i S a)) ∧
      BoundedCoeff l (b.drift (B.cylinders.operator D) r) ∧
      (∀ s, Path.origin (b.drift (B.cylinders.operator D) r s) = displacement D q s) ∧
      Path.Move.Agree l (scale (displacement D q) w m)
        (Path.Move.values (b.drift (B.cylinders.operator D) r) (fun _ => displacement D q))
        (fun _ s => displacement D q (s+1)) ∧
      ∀ (p : ℕ → Letters A), let y := fun s => D.read (p s) - D.read (q s 0)
        Tendsto y l (𝓝 0) → Comparison l (scale y w m) Q L b (fun s _ => p s) →
        ∀ i S, Accurate l y (scale y w m) (fun s => entries (p s)) (B.cylinders.words b r i) S := by
  obtain ⟨r,hb,hf,ho,ha⟩ :=
    Reading.generate_fixed Q L h hρ hq h₀ h₁ hu hc D hD hδ he hQ hT hU
  have hx {z : ℕ → X} (hz : Tendsto z l (𝓝 0)) :
      PositiveScale l (scale z w m) ∧ Large l (scale z w m) n ∧
      ∀ᶠ s in l, ‖z s‖ ≤ scale z w m s := by
    have hs : Small l z w := ⟨hz,hw.zero,hw.pos.mono fun _ hi => hi.le⟩
    refine ⟨hs.positive hw.pos hm,?_,hs.nonneg.mono fun _ hi =>
      le_add_of_nonneg_right (pow_nonneg hi _)⟩
    intro j
    filter_upwards [(Weight.room hs hw.pos hm hJ hj).interior j,hn] with s h₁ h₂
    exact h₁.trans h₂
  refine ⟨r,hb,hf,ho,?_,?_⟩
  · have hd' (N : ℕ) : (fun s => restartDisplacement D q s - displacement D q s) =O[l]
        fun s => w s^N := by
      refine (hr N).congr_left fun s => ?_
      rw [restartDisplacement,displacement,sub_sub_sub_cancel_right]
    have hu' := Path.Move.restart_bound hd hd'
    obtain ⟨h₁,h₂,h₃⟩ := hx (hu'.trans_tendsto hw.zero)
    obtain ⟨v,d,c,H,hp,ht,hl⟩ := hv
    exact Path.Move.restart hf hw hm hd hd'
      (ha _ _ v (fun s => q (s+1)) d c H h₁ h₂ h₃ (Eventually.of_forall fun _ => rfl)
        hp ht hl).2.1
  intro p y hy hv'
  obtain ⟨v,d,c,H,hp,ht,hl⟩ := hv'
  obtain ⟨h₁,h₂,h₃⟩ := hx hy
  exact (ha _ y v (fun s _ => p s) d c H h₁ h₂ h₃ (Eventually.of_forall fun _ => rfl)
    hp ht hl).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer
end
