module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Vacant

/-! The only word tests left after the geometric argument are the
finite physical menu readings in the vacant regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad

open Network Network.Flow Filter Finset
open Slot (Mass Room)
open Letter.Period.Magnetic.Report (tile)
open Recovery.Letter (Word)
open Network.Eliminate (low)
open High.Interpret (Stamp)
open scoped Classical Topology

variable {κ A : Type} [Fintype κ] [Fintype A] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u K J B : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} (X : High.Supply κ Q Δ p d u η) {Ω : Type*}
    {m M N n l r L : ℕ}

local notation "E" => Mass X.F u

def tests {v₀ : ℝ} (w : Width X.F u v₀) (hm : 1 ≤ M) (v : Table.Map X.F.Tone) (C : Screen X.F u Ω) (Y : Fan X.F m M N n u)
    (V : Fin n → E) (D : Ω → Word A m → ℝ) :=
  C.tests X.h (X.F.put X.o η.width v) Y w hm V D

theorem supplied {v₀ : ℝ} (w : Width X.F u v₀) (hm : 1 ≤ M) (hl₀ : 1 ≤ l) (hd : 0 ≤ d) (hk : 0 ≤ K) (hl : l + (N-M) + 2 ≤ L)
    (hB : 1 ≤ B) (hA : fee X.F η (X.F.ratio.val^d) L ≤ B)
    (hb : J*‖X.m.Q‖ + (X.m.gain+1)*(1+K*‖X.m.Q‖) ≤ B) :
    ∀ᶠ v in 𝓝 X.base, ∀ t : Stamp X.h X.m.a X.o v, Mark.Similar t.L →
    ∀ (C : Screen X.F u Ω) (Y : Fan X.F m M N n u) (V : Fin n → E) (D : Ω → Word A m → ℝ),
      Y.b.fraction + u ≤ 1 → ‖Y.x Y.k‖ + (tile X.F m M).val < u →
      (∀ s : Finset (Fin n), (allowance X.m (X.F.ratio.val^d) K L)^s.card *
        ∏ i ∈ s, Y.attached η V i ≤ B) →
      Prepared X Y (tests X w hm v C Y V D) r l K J →
      Budget.Ledger (tests X w hm v C Y V D) r (X.F.ratio.val^d) B
        (allowance X.m (X.F.ratio.val^d) K L) (univ.erase Y.k) Y.bin (Y.attached η V) M N := by
  filter_upwards [X.close N,substitutions X] with v hv hv' t hs C Y V D hσ hr hT hp
  have h₁ := Real.one_le_rpow X.large.le hd
  have hR := C.runs X.h _ Y w hm V D (invariant t hs) h₁
  refine ledger hR X.radius h₁ hk hl hB hA ?_ hT
  intro a c ha hac hc he
  obtain ⟨q,b,f,P,hP,hJ,hz⟩ := hp a c ha hac hc he
  let Z := tests X w hm v C Y V D
  have hh (ω : Ω) (z : E) : Z.read ω a z = Z.read ω c (X.arc (c-a) v z) :=
    by
    have h₀ : a ≠ 0 := by omega
    have h₁' : c ≠ 0 := by omega
    simp only [Z,tests,Screen.tests,ite_eq_right h₀,ite_eq_right h₁']
    exact substitute Y X.h _ (C.cover ω) (invariant t hs) (hac.le.trans hc) hc
      hac he hσ hr (hv' t _) V z
  refine Budget.menu (f.lift P) (X.arc (c-a) v) hP
    (hv _ ((Nat.sub_le _ _).trans (hc.trans Y.b.terminal.le))) hh ?_ X.radius hac h₁ hB hJ hb
  intro ω y
  rw [← hh]
  exact f.observe P _ _ (hz ω) y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end
