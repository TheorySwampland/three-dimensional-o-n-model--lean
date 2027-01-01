module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Hypothesis

/-! Move the finite cutoff threshold outside the size-dependent lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready scene)
open Filter Finset WordJet PowerSeries Real Reference
open Meet.Mixing (mean)
open Survey (allowance)
open Profile (base)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Type} [Fintype A] [MeasurableSpace A]
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ}
    {a j k s : ℕ} {B L ε c C : ℝ}
    {R : ℕ → F.Tone → ℝ}
    {K : Channel a A} {Y : ℕ → Signal.Mark → ℕ × Finset Site}
    {m : Fin 2 → A → ℝ} {q : ℕ → ℤ → Letters A}
    {U : ℤ → Expansion ℕ A X}
    {r : Realization b t}

local notation "T" => fun j => Survey.panel K (Y j) m
local notation "G" => Profile.sample T U
local notation "Q" => q s (-(j:ℤ))



open TreeJet.Leaf (Close charge charge_pos)
variable {C₀ c₀ C₁ C₂ α δ : ℝ}

set_option maxHeartbeats 1800000 in
theorem Expenses.uniform (h : Expenses K Y m q U l F b P N ε C)
    (hv : Endpoints K Y m q l F b P N R ε C₁ B L c)
    (ho : Overflow K Y m q l F b P N ε C₂ C₀ c₀)
    (hB : 1 ≤ B) (hc : 0 < c₀)
    (hu : ∀ s n S, base ∘ Profile.test U s n (S := S) = mean (q s n) S)
    (k : ℕ) (ha : 0 < α) (hd : 0 < δ) :
    ∃ J : ℕ, ∀ᶠ s in l, ∀ t, F.size t ≤ P s →
    ∀ j ∈ Icc (Meet.Weight.start (max (max 1 C) (max C₁ C₂)) (F.size t)) (N s), J ≤ j →
    ∀ x, ‖x‖ ≤ 1 → ∀ w, Ready ε t j w →
      let Z := Survey.panel K (Y j) m (marks b t j w)
      Close Z (Profile.test U s (-(j:ℤ))) x (mean (q s (-(j:ℤ))) Z.sites)
        k (Arm.test α k j) C₀ δ (charge c₀) (2*B) j := by
  obtain ⟨d,_,h₁⟩ := TreeJet.Leaf.limit (A := A) (X := X) k C₀ hc
    (show 1 ≤ 2*B by linarith) ha hd
  obtain ⟨M,hM,hm⟩ := h d _ (div_pos (charge_pos hc) (by norm_num : (0:ℝ) < 3))
  let C₃ := max (max 1 C) (max C₁ C₂)
  obtain ⟨J,h₂⟩ := eventually_atTop.mp (h₁ M hM)
  refine ⟨J,?_⟩
  filter_upwards [hm,hv,ho] with s hs ht hz t ht' j hj hj'₀ x hx w hw
  obtain ⟨hj₀,hj₁⟩ := mem_Icc.mp hj
  have hj' {d : ℝ} (h : d ≤ C₃) : j ∈ Icc (Meet.Weight.start d (F.size t)) (N s) :=
    mem_Icc.mpr ⟨(Layer.later (F.size_nonneg t) h).trans hj₀,hj₁⟩
  obtain ⟨v,_,hr⟩ := ht t ht'
  obtain ⟨hp,hr'⟩ := hr j (hj' ((le_max_left ..).trans (le_max_right ..))) w hw
  have he := hz t ht' j (hj' ((le_max_right ..).trans (le_max_right ..))) w hw
  have hf := hs t ht' j (hj' ((le_max_right ..).trans (le_max_left ..))) x hx w hw
  let Z := Survey.panel K (Y j) m (marks b t j w)
  have hq : Z.Positive (base ∘ Profile.test U s (-(j:ℤ))) := by rw [hu]; exact hp
  have hl : Z.legs.card ≤ j := (Survey.panel_card ..).trans_le
    ((marks_length w).trans_le hw.length)
  exact h₂ j hj'₀ Z _ x _ (Profile.test_graded U s _) hq hp hl (hu ..) hr'.subword he
    (Survey.paid K (Y j) m (marks b t j w) U s _ _ _ x d _ hq hp (hu ..) hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
