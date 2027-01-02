module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Transport.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Priced
import Mathlib.Tactic.Linarith

/-! All subsets of the measured record have a common moment cost. No marked graph needs to be chosen in advance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Transport

open Critical Filter Finset Real TreeJet WordJet Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index thickness shell)
open Meet.Mixing (mean)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g j s k : ℕ} {K : Channel (width m) A}
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X} {q : ℕ → ℤ → Letters A}
    {l : Filter ℕ} {N : ℕ → ℕ} {w : List Signal.Mark}
    {B H c δ α : ℝ}


def Scores (K : Channel (width m) A) (g : ℕ) (mark₀ : Fin 2 → A → ℝ)
    (q : ℕ → ℤ → Letters A) (l : Filter ℕ) (N : ℕ → ℕ) (B : ℝ) :=
  ∃ d : ℕ, ∀ᶠ s in l, ∀ j ∈ Icc d (N s), ∀ w,
    Expense.Record K g j w → Scored K g j w mark₀ (q s (-(j:ℤ))) B

variable (hf : Fees K g mark q U l N)
    (he : ∀ s n S, Profile.base ∘ Profile.test U s n (S := S) = mean (q s n) S)
    (hB : 1 ≤ B) (hs : Scores K g mark q l N B)
include hf he hB hs

open Density.Unchanged (cover Covered Bounded)
open Density.Graph.Measure (Priced)

omit [MeasurableSingletonClass A] in
set_option maxHeartbeats 1800000 in
theorem product (k r : ℕ) (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, ∀ᶠ s in l, ∀ j ∈ Icc d (N s), ∀ w,
      Expense.Record K g j w → Priced (Survey.panel K (Entry.thin m g j) mark w) U s j k r (B+1) ε := by
  obtain ⟨d₀,h₀⟩ := hs
  obtain ⟨d,_,h₁⟩ := cover (A := A) (X := X) (B := B) k r hr hε
  obtain ⟨M,hM,d₁,hm⟩ := hf d (Profile.degree d*(4*d)) _ (div_pos (Leaf.charge_pos hε) (by norm_num : (0:ℝ) < 3))
  obtain ⟨j₀,h₂⟩ := eventually_atTop.mp (h₁ M hM)
  refine ⟨max (max d₀ d₁) j₀,?_⟩
  filter_upwards [h₀,hm] with s hu hv j hj w hw x hx E hE
  obtain ⟨hl,hr'⟩ := mem_Icc.mp hj
  let Y := Entry.thin m g j
  let T := Survey.panel K Y mark w
  let p := mean (q s (-(j:ℤ))) (Survey.sites K Y w)
  obtain ⟨hp,hp'⟩ := hu j (mem_Icc.mpr ⟨by omega,hr'⟩) w hw
  have hq : (T).Positive (Profile.base ∘ Profile.test U s (-(j:ℤ))) := by rw [he]; exact hp
  have hn : (T).legs.card ≤ j := (Survey.panel_card ..).trans_le hw.parcel.count
  have hy := hv j (mem_Icc.mpr ⟨by omega,hr'⟩) w hw x hx
  have hcov := h₂ j (by omega) T _ _ x (Profile.test_graded U s _) hq hp hn (he ..) hp'
    (Survey.paid K Y mark w U s _ _ _ x d _ hq hp (he ..) hy)
  have hh (f : (T).Test) : Profile.base (Profile.test U s (-(j:ℤ)) f) = p f :=
    congrFun (he ..) _
  simp_rw [hh]
  exact Covered.moment T _ p x hcov hp
    (pow_nonneg (show 0 ≤ B+1 by linarith only [hB]) _) (fun o _ _ h =>
      Bounded.product T _ x h E hE)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Transport
end
