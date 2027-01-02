module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Residue.Propagation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Residue.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transfer.Window
import Mathlib.Tactic.Positivity

/-! Select one spatial cutoff for a full panel, starting from any moving depth for which the cylinder estimate is available. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue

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
    {b : Book κ} {F : Flow.Frame κ} {m g s j k r : ℕ}
    {K : Channel (width m) A} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Expansion ℕ A X}
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ}
    {R : ℕ → F.Tone → ℝ}
    {α ε Z C C₀ C₁ C₂ L c H M B σ : ℝ}
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ → ℤ → Letters A}
local notation "Y" => fun j => Entry.thin m g j
open Meet (PositiveScale depth window)
open Meet.Weight (Room)
open Meet.Taylor (table)

variable [FiniteDimensional ℝ X]
    {w : ℕ → ℝ}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}
    {b₀ k₀ n : ℕ}


open Density.Transfer (extent)

def Cylinder (q : ℕ → ℤ → Letters A) (U : ℤ → Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (l : Filter ℕ) (N : ℕ → ℕ) : Prop :=
  ∀ J : ℕ → ℕ, Tendsto J l atTop → (∀ᶠ s in l, J s ≤ N s) →
    ∀ k b : ℕ, ∃ r : ℕ, 2 ≤ r ∧ ∀ M : ℕ, ∃ L : ℕ, ∀ᶠ s in l,
      ∃ n, extent b (J s) ≤ n ∧ n ≤ extent L (J s) ∧
      ∀ {S : Finset Site}, S ⊆ box (extent b (J s)) →
      ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ∃ hq : ∀ S₀ z, 0 < entries (q s (-(J s:ℤ))) S₀ z,
      Estimate (table (q s (-(J s:ℤ))) hq S) k r (exp (-(M:ℝ)*J s))
        (Density.error U s (J s) (V s (J s)) x y (box n))

def Bound (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (U : ℤ → Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (F : Flow.Frame κ) (b : Book κ) (P : ℕ → ℝ) (α C : ℝ) (k b₀ M s j L : ℕ) :=
  ∃ n : ℕ, extent b₀ j ≤ n ∧ n ≤ extent L j ∧
    ∀ t, F.size t ≤ P s → Meet.Weight.start C (F.size t) ≤ j →
    ∀ u, Ready α t j u → ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      let T := Survey.panel K (Entry.thin m g j) mark (marks b t j u)
      testNorm k 1 (pulse T (Profile.test U s (-(j:ℤ))) x
        (Density.error U s j (V s j) x y (box n))) ≤ exp (-(M:ℝ)*j)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Bound.mono {a a' M : ℕ} (h : Bound K g mark U V F b P α C k b₀ M s j a)
    (he : a ≤ a') : Bound K g mark U V F b P α C k b₀ M s j a' := by
  obtain ⟨n,hl,hu,hp⟩ := h
  exact ⟨n,hl,hu.trans (Nat.ceil_mono (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (Nat.cast_nonneg _)))),hp⟩

set_option maxHeartbeats 2200000 in
theorem uniform_cut (hw : PositiveScale l w) (hr : Room l w P N)
    (hist : Whitney.Mark.History K g F b α C)
    (hp : Propagates K g mark q U l F b P N α C) (h : Cylinder q U V l N)
    (k M : ℕ) (hb₀ : Layout.budget m 1 ≤ b₀) :
    ∃ L : ℕ, ∀ᶠ s in l, ∀ j ∈ Icc (depth w 1 s) (N s), Bound K g mark U V F b P α C k b₀ M s j L := by
  refine select hw hr (fun _ _ _ _ hL hv => Bound.mono hv hL) ?_
  intro J hJ ht
  obtain ⟨r,hr₀,he⟩ := h J hJ ht k b₀
  obtain ⟨n,hn⟩ := hp k M
  obtain ⟨d,hd⟩ := hn r ((by decide : 1 ≤ 2).trans hr₀)
  obtain ⟨L,hL⟩ := he n
  refine ⟨L,?_⟩
  filter_upwards [hd,hL,hJ.eventually_ge_atTop d,ht] with s hs hcut hlow hhigh
  obtain ⟨W,hl,hu,hW⟩ := hcut
  refine ⟨W,hl,hu,?_⟩
  intro t ht' hj u hu' x y hx hy T
  have hsites : T.sites ⊆ box (extent b₀ (J s)) := (hist t (J s) hj u hu').sites.trans
    (Critical.Cut.box_subset (Nat.ceil_mono (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb₀) (Nat.cast_nonneg _)))))
  obtain ⟨hq,hc⟩ := hW hsites x y hx hy
  exact hs t ht' _ (mem_Icc.mpr ⟨hj,hhigh⟩) hlow x hx u hu' hq _ hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue
end
