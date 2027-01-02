module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Depth
import Mathlib.Tactic.Positivity

/-! Uniform certificates for all marks of one visit. A numerical depth floor may depend on the order, while the coefficient multiplying the template size stays fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Network
open Network.Flow.Mark (Book)
open Meet.Mixing (mean)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index thickness shell)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : Book κ} {F : Flow.Frame κ} {m g s j k : ℕ}
    {K : Channel (width m) A} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Expansion ℕ A X}
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ}
    {R : ℕ → F.Tone → ℝ}
    {α ε Z C C₀ C₁ C₂ L c H M B σ : ℝ}
    {p : Read.Budget k}
local notation "Y" => fun j => Entry.thin m g j
local notation "T" => fun j => Survey.panel K ((Y) j) mark
local notation "V" => Profile.sample T U
local notation "D" => Profile.test U s (-(j:ℤ))

open Equator.Window.Ramp.Budget.Plan.Scale (Growth State)
open Recovery.Letter.Restart.Symmetry (Group3)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ → ℤ → Letters A} {ν : State} {β : Group3 →* Equiv.Perm A} {a₀ a₁ μ : ℝ}

variable [Nonempty A]

def Visit (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X) (l : Filter ℕ) (F : Flow.Frame κ)
    (b : Book κ) (P : ℕ → ℝ) (N : ℕ → ℕ) (ε C c M Z H L : ℝ) :=
  ∀ α > (0:ℝ), ∀ k : ℕ, ∃ d : ℕ, ∀ᶠ s in l,
    ∀ t, F.size t ≤ P s → ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s), d ≤ j →
    ∀ p : Read.Budget k, Read.Rates p j α (c/2) M Z H →
    ∀ hb : Baseline U s (-(j:ℤ)), ∀ x : X, ‖x‖ ≤ 1 → ∀ w, Ready ε t j w →
      Trial K g j mark (marks b t j w) p H L c hb x

variable [Fintype κ] [DecidableEq κ]

set_option maxHeartbeats 2000000 in
theorem visits (hr : History K g F b ε C)
    (ha : Growth ν a₀ a₁) (hμ : 0 ≤ μ)
    (hsrc : Contact.Sources ν K g mark β q l F b P N ε C₀ μ)
    (hv : ∀ s n, Consistent U s n)
    (he : ∀ s n S, Profile.base ∘ Profile.test U s n (S := S) = mean (q s n) S)
    (hp : Production l N K U)
    (hex : Contact.Expenses K Y mark q U l F b P N ε C₀)
    (hend : Contact.Endpoints K Y mark q l F b P N R ε C₀ B L σ)
    (ho : Contact.Overflow K Y mark q l F b P N ε C₁ H c)
    (hc₀ : C₀ ≤ C) (hc₁ : C₁ ≤ C) (hB : 1 ≤ B) (hc : 0 < c) (hH : 1 ≤ H) :
    ∃ M > (0:ℝ), ∃ Z ≥ (1:ℝ),
      Visit K g mark U l F b P N ε C (Leaf.charge c) M Z H (2*B) := by
  obtain ⟨Z,hZ,hz⟩ := Expense.marker_bound mark
  obtain ⟨M,hM,hn⟩ := upper hr ha hμ hsrc hv he hex hc₀
  refine ⟨M,hM,Z,hZ,fun α hα k => ?_⟩
  obtain ⟨d₁,h₁⟩ := hn α hα k
  obtain ⟨d₂,h₂⟩ := payment he hex hend ho hc₀ hc₁ hB hc hα k
  obtain ⟨d₃,h₃⟩ := late_rect (hp.stable (Layout.budget m 1) k hα (by norm_num : (0:ℝ) < 1/2)
    (Read.precision (Leaf.charge c/2) M))
  obtain ⟨d₄,h₄⟩ := eventually_atTop.mp (absorb (Leaf.charge_pos hc) (Leaf.defect k (2*B)))
  refine ⟨max (max d₁ d₂) (max d₃ d₄),?_⟩
  filter_upwards [h₁,h₂,h₃] with s hs ht hu t hsize j hj hj' p hpay hb x hx w hw
  have hw₀ := hr t j (mem_Icc.mp hj).1 w hw
  have hn₀ := hs t hsize j hj (by omega) x hx w hw
  have he₀ := ht t hsize j hj (by omega) x hx w hw
  have hst : StableLaw K (Layout.budget m 1) j k (Arm.test α k j) (1/2)
      (exp (-Read.precision (Leaf.charge c/2) M*j))
      (table hb (Survey.sites K (Entry.thin m g j) (marks b t j w)) x) :=
    hu j (mem_Icc.mpr ⟨by omega,(mem_Icc.mp hj).2⟩) hb x hx _ hw₀.sites
  refine ⟨hv s (-(j:ℤ)),?_,?_,hH,hpay.clip.ge,?_,?_,fun i => (hn₀ i).1,?_,?_,?_⟩
  · rw [hpay.radius,hpay.tail]; exact hst
  · rw [hpay.marker]; exact hz
  · rw [hpay.error]; exact h₄ j (by omega)
  · rw [hpay.radius]; exact he₀.1
  · rw [hpay.radius]; exact fun i => (hn₀ i).2.1
  · rw [hpay.radius,hpay.bound]; exact fun i => (hn₀ i).2.2
  rw [hpay.radius,hpay.error]; exact he₀.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark
end
