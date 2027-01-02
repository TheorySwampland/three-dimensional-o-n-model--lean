module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Response.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Fee.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Fee.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window.Collection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Threshold
import Mathlib.Tactic.Linarith

/-! Control the number of reference terms and their common half-weight independently of the late depth multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Critical Filter Finset Real WordJet TreeJet Reference
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open scoped Classical Topology

variable {κ A X : Type} [Fintype κ] [DecidableEq κ] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {b : Book κ} {l : Filter ℕ} {w : ℕ → ℝ} {P : ℕ → ℝ} {N : ℕ → ℕ}
    {m g N₀ : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {mark : Fin 2 → A → ℝ} {Y : ℕ → Signal.Mark → ℕ × Finset Site}
    {q : ℕ → ℤ → Letters A} {U : ℤ → Reference.Expansion ℕ A X}
    {M : ℕ → F.Tone → ℝ} {R ρ : Spacing} {C B L c α ε : ℝ}


open Meet (window depth PositiveScale)
open Lag.Endcap
open PowerSeries (coeff)
local notation "Y₀" => fun j => Survey.shell m g (Survey.thickness 4 j)

def Budgeted (l : Filter ℕ) (w : ℕ → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ) (F : Flow.Frame κ)
    (b : Book κ) (α : ℝ) (k N₀ : ℕ) (D₀ L₀ : ℝ) : Prop :=
  ∀ᶠ D in atTop, ∀ᶠ s in l,
    let j := depth w D s
    ∀ t : F.Tone, F.size t ≤ N₀*window w s →
    ∀ u : Contact.Words t, Ready α t j u →
    let p := Contact.marks b t j u
    let T := Survey.panel K (Survey.shell m g (Survey.thickness 4 j)) mark p
    Expense.Record K g j p ∧ (p.length:ℝ) ≤ L₀*window w s ∧
      ∀ x : X, ‖x‖ ≤ 1 →
        testNorm k 1 (PowerSeries.C (1/2:ℝ) * T.series (Profile.test U s (-(j:ℤ))) x) ≤
          exp (D₀*window w s)

set_option maxHeartbeats 1000000 in
theorem budgeted (hw : PositiveScale l w) (hroom : Meet.Weight.Room l w P N)
    (h : Exchange.Inputs l N K β q U) (hc : Meet.Mixing.Interior K)
    (hr : Adjust.Geometry F b m g 1 N₀ R ρ α)
    (hex : Contact.Expenses K Y₀ mark q U l F b P N α C)
    (hend : Contact.Endpoints K Y₀ mark q l F b P N M α C B L c)
    (hC : 1 ≤ C) (hB : 1 ≤ B) (hL : 0 ≤ L) (k n : ℕ) :
    ∃ D₀ ≥ (0:ℝ), ∃ L₀ ≥ (1:ℝ), Budgeted l w U K g mark F b α k n D₀ L₀ := by
  obtain ⟨Z,hZ,hlen⟩ := Magnetic.Word.Geometry.length
    ((mul_pos zero_lt_two ρ.property).trans_le hr.spread) F
  have hg : 16 ≤ (g:ℝ)*α := by
    linarith only [hr.gap,mul_le_mul_of_nonneg_left hr.spread (Nat.cast_nonneg (α := ℝ) g)]
  obtain ⟨A₀,hA₀,hrec⟩ := Expense.record b hr.width_eq hc hr.short hr.margin.positive.le
    (lt_of_lt_of_le (by decide) hr.index) hg
  let K₀ := Survey.allowance B L
  let X₀ := Z*n+1
  have hX₀ : 1 ≤ X₀ := le_add_of_nonneg_left (mul_nonneg
    (zero_le_one.trans hZ) (Nat.cast_nonneg _))
  have hK₀ : 1 ≤ K₀ := (by linarith only [hB] : 1 ≤ 2*B).trans (Survey.enough hB hL)
  refine ⟨Fee.weight K₀ X₀,Fee.weight_nonneg hK₀ hX₀,X₀,hX₀,?_⟩
  filter_upwards [eventually_ge_atTop 1,Meet.Weight.valid hC hw n,Meet.Weight.valid hA₀ hw n]
    with D hd hv hv'
  obtain ⟨D₁,_,hreg⟩ := Response.register h hex hend hB hL k (Fee.small_mem D).1
  filter_upwards [hv,hv',hroom.graphs n,hroom.interior D,Fee.time hw hd,hreg,
    (tendsto_exp_atTop.comp hw.window_top).eventually_ge_atTop D₁]
    with s h₀ h₁ h₂ h₃ htime hs hD j t ht u hu p T
  have hn : (↑(p.length+1:ℕ):ℝ) ≤ X₀*window w s :=
    Fee.length htime.1 hZ ht (hlen t j u hu)
  refine ⟨hrec t j (h₁ _ ht) u hu,(Nat.cast_le.mpr (Nat.le_succ _)).trans hn,?_⟩
  intro x hx
  have hw₁ := (hs t (ht.trans h₂) j (mem_Icc.mpr ⟨h₀ _ ht,h₃⟩) x hx u hu).1
  exact Fee.multiplier hK₀ hn htime.2.2 hD hw₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
