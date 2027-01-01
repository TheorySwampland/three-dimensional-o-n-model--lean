module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Finite
import Mathlib.Tactic.NormNum

/-! A simultaneous estimate at every order follows from the same
inspection of each complete interval on the incoming process. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Carrier.Contact (Words Follows)
open Spectrum (Base Admitted)
open Joining.Lifting (Frame)
open scoped Classical Topology Ring

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n N k a : ℕ} {q : Letters A} {L : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {x : Base β L q}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {C H c d e : ℝ}
    {I : Type} {l : Filter I} {p : I → Letters A} {y : ∀ i, Base β L (p i)}
    {M : ℕ → Hilbert q →ₗ[ℝ] F} {R : ∀ i, ℕ → Hilbert (p i) →ₗ[ℝ] F}

open Carrier.Tier (Slim)
open Carrier.Balance (FixedOn NormLE slim_lower)
open Real (exp log)

variable [Nonempty A]

def GrowthBound (x : Base β L q) (c C : ℝ) : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Frame x F} {N k : ℕ} {B : ℝ}, f.Supported N B → 0 < B → 2 ≤ k →
      f.Crude k (Lifting.Frame.slope k c) (Lifting.Frame.amount N k B c C) (3*log (width m:ℝ))

open UniqueCFT.Report (Law)
open Carrier
open History (Stage)
open Carrier.Balance (Book)
open Joining.Projection (Bounds)

variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {M L₀ : ℕ} {a₀ a₁ : Bounds} {r : Carrier.Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {τ : Seed.Tariff} {P Q E Z : ℝ}

theorem growth_bounds (hm : 1 ≤ m) (hM : 0 < M) (hd : 0 < d) (hZ : 0 < Z)
    (hP : 0 < P) (L₀ : ℕ) :
    ∃ C > (0:ℝ), ∀ {q : Letters A},
      Passage.Tested β L a₀ a₁ t s τ M L₀ e E d Z P Q q → ∀ x : Base β L q,
        GrowthBound x (d/4) C := by
  have hB : (1:ℝ) < width m := by exact_mod_cast (show 1 < width m by unfold width; omega)
  obtain ⟨C,hC,hg⟩ := Growth.shielded (β := β) (a := a₁) (t := t) (s := s) hd hZ L₀
  refine ⟨C,hC,?_⟩
  rintro q ⟨v,u,_,_,_,_,_,hi,hv,N,hN,z,hz⟩ x F _ _ f n k B hf hb hk
  have hbox : Precision.Volume u.strict v.strict (width m) (M+1) := ⟨P,hP,hv⟩
  have hw := Experiment.words (hbox.boxes hB) hB hM
  have ha := (Passage.series_limit u.interior z hz hm (hM.trans_le hN)).2
  exact hf.crude (x := u) hb hw ha (hg u hi) (div_pos hd (by norm_num)) hC.le hk
    (zero_lt_one.trans hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
