module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Room
import Mathlib.Tactic.Positivity

/-! Take the same depth in both windows and read every ordinary word in the two directions. The comparison constants are independent of the final order. -/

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
variable {w : ℕ → ℝ} {d : ℕ → X} {D₀ b₀ : ℕ} {x x' : X}
open Meet (PositiveScale depth window lower_depth)
open Asymptotics
variable {f : ℕ → ℕ → List Signal.Mark → X → Direction}
open Meet.Weight (Room)

def Both (l : Filter ℕ) (w : ℕ → ℝ) (d : ℕ → X)
    (F : Flow.Frame κ) (b : Book κ) (f : ℕ → ℕ → List Signal.Mark → X → Direction)
    (ε c L : ℝ) : Prop :=
  ∀ b₀ : ℕ, ∀ᶠ D₀ in atTop, ∀ C > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∀ᶠ s in l,
    let j := depth w D₀ s
    ∀ t, F.size t ≤ b₀*window w s → ∀ y, ‖y‖ ≤ C*w s →
    ∃ (p : Read.Budget k) (x x' : X), ‖x‖ ≤ 1 ∧ ‖x'‖ ≤ 1 ∧
      p.t • x = d s+y ∧ p.t • x' = y ∧
      p.radius = Arm.test (Read.slope D₀) k j ∧ p.E = exp (-c*j) ∧
      ∀ u, Ready ε t j u →
      |Read.value k p.t (Contact.probe b f s j t x u) -
        Read.value k p.t (Contact.probe b f (s+1) j t x' u)| ≤ p.E*L^(u.card+1)

variable [Nonempty A]

set_option maxHeartbeats 2000000 in
theorem both (hw : PositiveScale l w) (hd : d =O[l] w) (ht : Tendsto (· + 1) l l)
    (h₀ : Room l w P N) (h₁ : Room l w (P ∘ (· + 1)) (N ∘ (· + 1)))
    (hb : ∀ s n, Baseline U s n)
    (hs : Sparse l w d K U)
    (hr : History K g F b ε C) (hC : 1 ≤ C)
    (hv : Visit K g mark U l F b P N ε C c M Z H L)
    (hc : 0 < c) (hM : 0 < M) (hZ : 1 ≤ Z) (hH : 1 ≤ H) (hL : 0 ≤ L) :
    Both l w d F b V ε (c/2) (costBase (2*H) L) := by
  intro u₀
  filter_upwards [Meet.Weight.valid hC hw u₀,eventually_ge_atTop 1] with D₀ hv₀ hd₀
  intro W hW
  have hs₀ := Read.slope_pos D₀
  have hs₁ := Read.precision_pos (half_pos hc) hM
  filter_upwards [Read.late hs₀ (half_pos hc) hM hZ hH,
    sparse hw hs D₀ hW (add_pos hs₁ zero_lt_one)] with k hk hs'
  obtain ⟨z,hz⟩ := hv _ hs₀ k
  have hj := Read.depth_top hw hd₀
  filter_upwards [h₀.graphs u₀,h₁.graphs u₀,h₀.interior D₀,h₁.interior D₀,
    hv₀,hj.eventually hk,hj.eventually_ge_atTop z,hz,ht.eventually hz,hs',
    Read.transport hw hd D₀ W]
    with s hP hP' hN hN' hvalid hpay hj' hfirst hlast hl hmove
  intro j t hsize y hy
  obtain ⟨p,hp⟩ := hpay
  obtain ⟨x,x',hx,hx',he,he'⟩ := hmove k y hy
  rw [← hp.argument] at he he'
  refine ⟨p,x,x',hx,hx',he,he',hp.radius,hp.error,?_⟩
  intro u hu
  have hj₀ := hvalid _ hsize
  have h := hr t j hj₀ u hu
  have hq := hb s (-(j:ℤ))
  have hq' := hb (s+1) (-(j:ℤ))
  have z₁ := hfirst t (hsize.trans hP) j (mem_Icc.mpr ⟨hj₀,hN⟩) hj' p hp hq x hx u hu
  have z₂ := hlast t (hsize.trans hP') j (mem_Icc.mpr ⟨hj₀,hN'⟩) hj' p hp hq' x' hx' u hu
  have hword := words h z₁ z₂ (hl y hy p x x' he he' hq hq' _ h.sites) hp.smaller hL
  rw [Contact.marks_length,hp.clip] at hword
  exact hword

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark
end
