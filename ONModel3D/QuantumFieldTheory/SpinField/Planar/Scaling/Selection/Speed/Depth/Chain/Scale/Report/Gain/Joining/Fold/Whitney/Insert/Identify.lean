module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Weighted

/-! Identify the compared quantities with the exact marked insertions at the common depth, including the pointwise derivative direction and the original cell volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

open Critical Filter Reference PowerSeries WordJet Asymptotics
open Meet (PositiveScale BoundedCoeff window depth)
open Meet.Weight (actual Room)
open Meet.Reading (positive Hilbert)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)
open Actual Potential Network
open Selection.Path (origin)
open Selection.Path.Series (Family)
open Selection.Path.Move (Translates)
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report (layers)
open Lag.Recenter (row Follows Span)
open Lag (marks volume)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    {d : Directions p B} {mark : Fin 2 → A → ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × Test.Dual A))} {δ : ℕ → X}
    {N : ℕ → ℕ}

variable {σ : Type*} {l : Filter σ} {s j i : σ → ℕ} {y z : σ → X}
    {ι : Type} (F : Flow.Frame ι) {b : ℕ}

local notation "t₀" => fun u => s u - j u
local notation "t₁" => fun u => s u - j u + 1
local notation "s₁" => fun u => s u + 1
local notation "aa" => w ∘ s

theorem Data.identify (h : Data d mark U R δ J N) {t j : ℕ} (hj : 1 ≤ j)
    (hp : Lag.Panel.Same (Actual.Window.direction R (fun _ => -(j:ℤ)) t)
      U (localTable p (move (-(j:ℤ)) t)) t j)
    (i : ℕ) (x y : X) (k : Fin F.ends.count) (n : ℕ) :
    WordJet.read n (counted F d mark U R t j i (move (-(j:ℤ)) t) x y k) =
      volume F i j * WordJet.read n (Lag.inserted d R U mark t j (marks F i j k) x y) := by
  have he := factor d mark (marks F i j k) R U t j (h.zero t) hp x y
  rw [he,normalize,counted,Lag.Ordinary.argument,ite_eq_right (by omega : -(j:ℤ) ≠ 0)]
  simp only [WordJet.read,coeff_C_mul,Finset.mul_sum]

theorem Data.each (h : Data d mark U R δ J N) (hs : Span l g w b s j)
    (hm : 1 < width m) (hF : F.period = (width m:ℝ)) (h₀ : F.ends.unit.val ≤ 1)
    (hb : 2 ≤ b) (hj : j = depth w b ∘ s) (hi : ∀ᶠ u in l, 4*i u ≤ j u)
    (hy : ∀ᶠ u in l, ‖y u‖ ≤ w (s u)) (hz : ∀ᶠ u in l, ‖z u‖ ≤ 1)
    (k : Fin F.ends.count) (M : ℕ) :
    ∀ᶠ n in atTop, ∀ᶠ u in l,
      let G := marks F (i u) (j u) k
      |volume F (i u) (j u) *
        (WordJet.read n (Lag.inserted d R U mark (s u+1) (j u) G (y u) (z u)) -
        WordJet.read n (Lag.inserted d R U mark (s u) (j u) G (δ (s u)+y u) (z u)))| ≤
          w (s u)^M := by
  have hp := h.priced F hs hm hF h₀ hb hj hi hy hz k
  obtain ⟨P,hP,hP'⟩ := h.room
  subst j
  have hd := Read.depth_top h.speed (one_le_two.trans hb)
  filter_upwards [hp.bound (hs.scale h.speed) M] with n hn
  filter_upwards [hn,hs.before h.speed h.broad h.late,hs.visit.eventually h.panel,
    (h.shifted.comp hs.visit).eventually h.panel,hs.visit.eventually (hP.interior b),
    hs.visit.eventually (hP'.interior b),hs.visit.eventually (hd.eventually_ge_atTop 1)]
    with u hu ht hp hp' h₁ h₂ h₃
  let r := (depth w b ∘ s) u
  have he := h.identify F h₃ (hp _ h₁ h₃) (i u) (δ (s u)+y u) (z u) k n
  have he' := h.identify F h₃ (hp' _ h₂ h₃) (i u) (y u) (z u) k n
  have hs₀ : move (-(r:ℤ)) (s u) = s u-r := by unfold move; omega
  have hs₁ : move (-(r:ℤ)) (s u+1) = s u-r+1 := by unfold move; omega
  dsimp only [Function.comp_apply,value] at hu he he' ht hs₀ hs₁ ⊢
  dsimp only [r,Function.comp_apply] at hs₀ hs₁
  rw [hs₀] at he
  rw [hs₁] at he'
  rw [he,he',← mul_sub,abs_mul,abs_sub_comm,← abs_mul] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
