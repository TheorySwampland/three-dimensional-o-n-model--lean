module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Local.Trial
import Mathlib.Tactic.NormNum

/-! Read the first bound on the actual limiting process from the calibrated inspection. -/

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

theorem growth_bounds_local (hm : 1 ≤ m) (hM : 0 < M) (hd : 0 < d) (hZ : 0 < Z)
    (hP : 0 < P) (L₀ : ℕ) :
    ∃ C > (0:ℝ), ∀ {q : Letters A},
      Passage.LocalTested β L a₀ a₁ t s τ M L₀ e E d Z P Q q → ∀ x : Base β L q,
        GrowthBound x (d/4) C := by
  have hB : (1:ℝ) < width m := by exact_mod_cast (show 1 < width m by unfold width; omega)
  obtain ⟨C,hC,hg⟩ := Growth.shielded (β := β) (a := a₁) (t := t) (s := s) hd hZ L₀
  refine ⟨C,hC,?_⟩
  rintro q ⟨v,u,_,_,_,_,_,hi,hv,N,hN,z,hz⟩ x F _ _ f n k B hf hb hk
  have hw := Experiment.words (hv.boxes hB hP) hB hM
  have ha := (Passage.series_limit u.interior z hz hm (hM.trans_le hN)).2
  exact hf.crude (x := u) hb hw ha (hg u hi) (div_pos hd (by norm_num)) hC.le hk
    (zero_lt_one.trans hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
