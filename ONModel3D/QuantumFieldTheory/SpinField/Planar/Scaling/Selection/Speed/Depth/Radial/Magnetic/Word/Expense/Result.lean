module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Sources

/-! Price every magnetic word on the actual window. Its lower endpoint depends only on the physical source and the geometry, before the order and the requested exponent are chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1700000

open Critical Filter Finset Real Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Recovery.Letter (Sensor)
open Meet.Mixing (mean)
open Survey (shell thickness extentBox Index)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : ℤ → Expansion ℕ A X}
    {s j m g k n L : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {l : Filter ℕ} {N : ℕ → ℕ}
    {ν : State} {ε η α C C₀ M : ℝ} {v : Price ν m ε}
    {q : ℕ → ℤ → Letters A} {mark : Fin 2 → A → ℝ}
    {hc : Meet.Mixing.Interior K} {w : List Signal.Mark}
local notation "Y" => shell m g (thickness 4 j)
local notation "V" => Survey.sites K Y w
local notation "S" => box (extentBox m j)
local notation "G" => Profile.test U s (-(j:ℤ))
local notation "Q" => q s (-(j:ℤ))

open Network
open Network.Flow.Mark (Book)
open Contact (marks)
open Meet.Weight (start)

variable {κ : Type} {F : Flow.Frame κ} {P : ℕ → ℝ} {C' : ℝ}

theorem expenses (b : Book κ) (hm : F.period = (width m:ℝ)) (hc : Meet.Mixing.Interior K)
    (hb : b.unit.val ≤ 1) (he : 0 ≤ ε) (hg : 0 < g) (hε : 16 ≤ (g:ℝ)*ε)
    (ha : Growth ν α C) (hM : 1 ≤ M)
    (hs : Contact.Sources ν K g mark β q l F b P N ε C' M)
    (hp : Production l N K U) (hi : Internal l N β U)
    (hr : Respects β K) (hf : Marked β mark)
    (hbase : ∀ s n, Baseline U s n) (hco : ∀ s n, Consistent U s n)
    (hq : ∀ s n T, Profile.base ∘ Profile.test U s n («S» := T) = mean (q s n) T)
    (hbd : ∀ i T y, Meet.BoundedCoeff l (U i T y)) :
    ∃ C₀ ≥ (1:ℝ), C' ≤ C₀ ∧ Contact.Expenses K (fun j => shell m g (thickness 4 j))
      mark q U l F b P N ε C₀ := by
  obtain ⟨D,hD,hd⟩ := record b hm hc hb he hg hε
  let C₀ := max D C'
  have hd' : D ≤ C₀ := le_max_left ..
  have hC : C' ≤ C₀ := le_max_right ..
  refine ⟨C₀,hD.trans hd',hC,?_⟩
  intro k η hη
  have h₁ := Nat.one_lt_cast.mp (F.period_gt.trans_eq hm)
  obtain ⟨R,hR,hh⟩ := interval ha h₁ hc hM hp hi hr hf hbase hco hq hbd
    g k (Profile.degree k*(4*k)) hη
  refine ⟨R,hR,?_⟩
  filter_upwards [hh,hs.later hC] with s hu hv t ht j hj x hx w hw
  obtain ⟨L,hL,Y₀,hY,hy,hsource⟩ := hv t ht j hj
  obtain ⟨h₀,hj'⟩ := mem_Icc.mp hj
  have h := hd t j ((Layer.later (F.size_nonneg t) hd').trans h₀) w hw
  exact hu j hj' L hL Y₀ hY hy (marks b t j w) h (hsource w hw) x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
