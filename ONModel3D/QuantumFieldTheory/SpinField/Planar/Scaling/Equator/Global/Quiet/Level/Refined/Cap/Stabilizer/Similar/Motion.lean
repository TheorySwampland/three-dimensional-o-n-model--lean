module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Motion

/-! The two restricted increments agree exactly in the common scaled coordinate system, even for different original step sizes and different physical charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar

open Set Metric
open Cap.Window (ring)
open Swap (Narrow)
open Refined.Cell (tile index Resolves algebra anchor anchor_mem envelope sheets wide)
open Refined.Congruence (Twins Tracks Pairs)
open UniqueCFT.Geometry.Wedge (Motion conjugate)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : Set ℂ → VonNeumannAlgebra H} {Ω x : H} {U : Motion H}
    {V A B : Set ℂ} {c d : ℂ} {b i o a a' α m u : ℝ} {k : ℕ}
    {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
    {D : ι → Set ℂ} {D' : ι' → Set ℂ}

local notation "T" => ring c i o
local notation "T'" => ring 0 (α*i) (α*o)
local notation "φ" => place α c

variable {δ δ' : ℝ}

theorem motion (hα : 0 < α) (hu : α*b < 2) (hn : Narrow b i o)
    (hv : U Ω = Ω) (hc : ∀ A, IsOpen A → Bornology.IsBounded A →
      conjugate U (M A) = N (φ '' A))
    (hm : 0 < m) (ha : a ≤ 2*m) (ha' : a' ≤ 2*(α*m))
    (v : Swap.Setup M x Ω u c b δ i o a m false)
    (w : Swap.Setup N (U x) Ω u 0 (α*b) δ' (α*i) (α*o) a' (α*m) false) :
    v.alternate = w.alternate := by
  have hr := v.fixture
  have hr' := w.fixture
  have hn' := narrow hα hu hn
  have hg := twins hα hc hr.mesh.chart hr'.mesh.chart hr.belt hr'.belt
  have hp := Swap.far hn hr.belt hr.mesh.small_tiles hm ha false
  have hp' := Swap.far hn' hr'.belt hr'.mesh.small_tiles (mul_pos hα hm) ha' false
  obtain ⟨h₁,h₂⟩ := halves hα hn hr.core hr.disk hr.hull hr'.core hr'.disk hr'.hull
  have ht := (Restricted.of_tested hr.mesh.tested (index (envelope u) v.D T)).trim
  have ht' := (Restricted.of_tested hr'.mesh.tested (index (envelope u) w.D T')).trim
  have he := Swap.transfer hg hv ht ht' h₁ h₂ hp hp'
    (track hα hu hn hm v.rays w.rays (.inl rfl))
    (track hα hu hn hm v.rays w.rays (.inr (.inl rfl)))
    (track hα hu hn hm v.rays w.rays (.inr (.inr rfl)))
  unfold Swap.Setup.alternate
  rw [Swap.trim hn hr.core,Swap.trim hn' hr'.core,he,Valuation.four_swap]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar
end
