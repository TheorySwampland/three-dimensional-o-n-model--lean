module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Strips
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Passage

/-! Every accepted interval supports arbitrary bounded multiples of the final graph depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar

open Critical Reference Finset Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Magnetic.Word.Cross (gap Place)
open scoped Classical Topology

variable {j B m H t N k : ℕ} {u : Site} {C c : ℝ}


open MeasureTheory NonGaussian StatisticalMechanics WordJet
open Recovery.Layer.Band.Tree (power word pair word_measurable)
open Meet.Separation (remote measurable_remote)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Magnetic.Word.Random (Paid)
open Magnetic.Word.Cross (extended_mix later)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε : ℝ}

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [StandardBorelSpace A]
    {K : Reference.Channel (width m) A} {q : Letters A}
    (hi : Meet.Mixing.Interior K)
local notation "R" => power (Meet.Terminal.rule hi) t

variable {l : Filter ℕ} {w J : ℕ → ℝ} {T : ℕ → ℕ}
open Meet.Weight (actual)

def Guarded (ν : ProbabilityMeasure (SpinConfiguration 2)) (ε : ℝ)
    (hi : Meet.Mixing.Interior K) (l : Filter ℕ) (T : ℕ → ℕ) (q : ℕ → ℤ → Letters A) :=
  ∀ B : ℕ, ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ B*T s →
    ∀ t : ℕ, t+1 ≤ B*T s → Guards ν ε hi (q s i) t

variable {z : ℕ → Letters A}

omit [Nonempty A] in
theorem stationary (hv : ∀ᶠ s in l,
    Meet.Restart.Tagged.Visits ν ε hi (z s)) :
    Guarded ν ε hi l T (fun s _ => z s) := by
  intro B
  filter_upwards [hv] with s hs _ _ t _
  exact hs t

theorem segment {P : ℕ → Prop} (h : Common l w J) (hw : Meet.PositiveScale l w)
    (hp : ∀ᶠ s in l, P s) (B d : ℕ) :
    ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ B*actual w J s →
      let a := Depth.move i (s+d)
      ∀ v, a ≤ v → v ≤ a+B*actual w J s → P v := by
  have he := Meet.Weight.separation hw h.nonneg h.room
  filter_upwards [h.contains hw hp ((2*B+d:ℕ):ℝ),(he.1.trans he.2.1).bound one_pos,hw.large]
    with s hs hs' hws i hi a v hv hv'
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hs'
  have hp' : 1 ≤ actual w J s := by exact_mod_cast hws.trans ((le_abs_self _).trans hs')
  have h₁ : (2*B+d)*actual w J s < reach P s := by exact_mod_cast hs
  have h₂ := Nat.le_mul_of_pos_right d hp'
  rw [add_mul,mul_assoc] at h₁
  apply Depth.inside (P := P) (n := s)
  unfold a at hv hv'
  unfold Depth.move at hv hv'
  unfold Nat.dist
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar
end
