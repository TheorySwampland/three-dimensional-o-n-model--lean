module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Common
import Mathlib.Tactic.Linarith

/-! For the limiting disk energy the test algebra may be chosen on
any prescribed enlargement of the disk. The opposite energy accepts
the complementary algebra of any prescribed smaller concentric disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local

open Set Metric Filter
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Cell (envelope Dilates)
open Refined.Surface (Sample)
open Loop.Time
open scoped Topology Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x y u v Ω : H}
    {κ s a i b o : ℝ} {c : ℂ} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {step r : ℕ → ℝ} {E : Set ℂ}

def back (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ : ℝ) (step : ℕ → ℝ) (E : Set ℂ) :=
  other (M E) x Ω (Surface.one M x Ω κ step E)

structure Valid (G : Ground H) (x : H) (κ s : ℝ) (step : ℕ → ℝ) (E : Set ℂ) : Prop
    extends Vector G x κ s where
  budget : Surface.Budget (placed (planeNet G.net) s) x G.vacuum κ step E

variable [TopologicalSpace.SeparableSpace H]

local notation "P" => placed (planeNet G.net) s

theorem Valid.converges (h : Valid G x κ s step E) (hw : Window κ E)
    (hr : Surface.Sequence P x G.vacuum κ step E r) :
    Tendsto r atTop (𝓝 (Surface.one P x G.vacuum κ step E)) ∧
    Tendsto (fun n => other (P E) x G.vacuum (r n)) atTop (𝓝 (back P x G.vacuum κ step E)) := by
  have hm := converge h.state hw h.budget hr
  exact ⟨hm,(hm.sub_const _).add_const _⟩

def Law (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (κ : ℝ) (step : ℕ → ℝ)
    (c : ℂ) (b : ℝ) (x y u v : H) : Prop :=
  let E := ball c b
  let A z := ‖z‖^2*Surface.one M (ray Ω z) Ω κ step E
  let B z := ‖z‖^2*back M (ray Ω z) Ω κ step E
  (∀ o : ℝ, b < o → Four (M (ball c o)) x y u v Ω → A x + A y = A u + A v) ∧
    (∀ i : ℝ, i < b → Four (M (ball c i)).commutant x y u v Ω → B x + B y = B u + B v)

theorem law (q : Lower.Source G τ V) (hd : Dilates G) (hΩ : ‖G.vacuum‖ = 1)
    (ht : Target P κ c b) (hs : Tendsto step atTop (𝓝[>] 0))
    (hx : Valid G (ray G.vacuum x) κ s step (ball c b)) (hy : Valid G (ray G.vacuum y) κ s step (ball c b))
    (hu : Valid G (ray G.vacuum u) κ s step (ball c b)) (hv : Valid G (ray G.vacuum v) κ s step (ball c b)) :
    Law P G.vacuum κ step c b x y u v := by
  have hh := hs.eventually (common q hd hΩ hx.toVector hy.toVector hu.toVector hv.toVector ht)
  let r n := if h : ∃ z, Common P x y u v G.vacuum κ c b (step n) z then h.choose else (0:Values)
  have hm : ∀ᶠ n in atTop, Common P x y u v G.vacuum κ c b (step n) (r n) := by
    filter_upwards [hh] with n hn
    unfold r
    rw [dite_eq_left hn]
    exact hn.choose_spec
  have hw : Window κ (ball c b) := ⟨isOpen_ball,ht.inside.trans
    (Window.hull ht.ratio).inside,Transverse.Circles.ball _ ht.positive⟩
  have h₁ := hx.converges hw (r := fun n => (r n).1) (hm.mono fun _ h => h.1)
  have h₂ := hy.converges hw (r := fun n => (r n).2.1) (hm.mono fun _ h => h.2.1)
  have h₃ := hu.converges hw (r := fun n => (r n).2.2.1) (hm.mono fun _ h => h.2.2.1)
  have h₄ := hv.converges hw (r := fun n => (r n).2.2.2) (hm.mono fun _ h => h.2.2.2.1)
  have hc := hs.mono_right nhdsWithin_le_nhds
  have m := (hx.state.net.placed hx.state.scale).planar
  constructor
  · intro o ho he
    refine tendsto_nhds_unique_of_eventuallyEq ((h₁.1.const_mul (‖x‖^2)).add (h₂.1.const_mul (‖y‖^2)))
      ((h₃.1.const_mul (‖u‖^2)).add (h₄.1.const_mul (‖v‖^2))) ?_
    filter_upwards [hm,hc.eventually_lt_const (by linarith only [ho] : 0 < (o-b)/64)]
      with n hn ha
    obtain ⟨i',o',hg,hi,_⟩ := hn.2.2.2.2
    exact hi (he.mono hΩ (m.isotone (ball_subset_ball (by linarith only [hg.right.2,ha]))))
  intro i hi he
  refine tendsto_nhds_unique_of_eventuallyEq ((h₁.2.const_mul (‖x‖^2)).add (h₂.2.const_mul (‖y‖^2)))
      ((h₃.2.const_mul (‖u‖^2)).add (h₄.2.const_mul (‖v‖^2))) ?_
  filter_upwards [hm,hc.eventually_lt_const (by linarith only [hi] : 0 < (b-i)/64)]
    with n hn ha
  obtain ⟨i',o',hg,_,ho⟩ := hn.2.2.2.2
  exact ho (he.mono hΩ (UniqueCFT.Entropy.PulseWord.Algebra.anti
    (m.isotone (ball_subset_ball (by linarith only [hg.left.2,ha])))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local
end
