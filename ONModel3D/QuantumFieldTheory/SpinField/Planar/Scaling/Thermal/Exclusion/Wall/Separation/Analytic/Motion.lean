module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Movement

/-! Move the pair through a fixed exterior test, keeping the latter
unchanged. A signed integer displacement extends the path through
zero. Natural floor agrees with it on the original half-line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction (integral_translate_mul)
open NonGaussian.Threshold (free_at_chi)
open Delete.Exterior (position translated Near limits)
open scoped ENNReal Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
    {P : ℝ × κ × ι → Pair} {Y : κ → ι → Wall.Observable} {a : κ → ℝ}
    {D : κ × ι → Set Site} {q b : Fin 3} {s d C M u : ℝ}

def offset (b : Fin 3) (n : ℕ) (u : ℝ) : Site := Pi.single b ⌊u*n⌋

def readPair (p : Pair) (w : Site) (H : Reading) : ℝ :=
  ∫ σ, p.source (shift (-w) σ) * H σ ∂vacuum

theorem map_read {H : Reading} (hH : Valid H) (p : Pair) (w : Site) :
    (∫ σ, H σ ∂(fieldMeasure p).toMeasure.map (shift w)) = readPair p w H := by
  have hp : IsBoundedObservable p.source :=
    .of_continuous (p.X * p.Y).continuous
  have he := integral_translate_mul free_at_chi (-w) hp
    (show IsBoundedObservable H from ⟨hH.1,1,hH.abs⟩)
  rw [neg_neg] at he
  rw [integral_map (continuous_shift _).measurable.aemeasurable hH.1.aestronglyMeasurable]
  refine Eq.trans ?_ he.symm
  change (∫ σ, H (shift w σ) ∂vacuum.withDensity (fun σ => ENNReal.ofReal (p.source σ))) = _
  rw [integral_withDensity_eq_integral_toReal_smul p.source_measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change (ENNReal.ofReal (p.source σ)).toReal • H (shift w σ) = p.source σ * H (shift w σ)
  rw [ENNReal.toReal_ofReal (p.source_nonneg σ),smul_eq_mul]

def motion (N : ι → ℕ) (b : Fin 3) (P : κ × ι → Pair) (H : κ × ι → Reading)
    (u : ℝ) (z : κ × ι) := readPair (P z) (offset b (N z.2) u) (H z)

theorem motion_eq {H : κ × ι → Reading} (hH : ∀ z, Valid (H z)) (hu : 0 ≤ u)
    (P : κ × ι → Pair) (N : ι → ℕ) (b : Fin 3) (z : κ × ι) :
    (∫ σ, H z σ ∂moved N b (fun w => (fieldMeasure (P w)).toMeasure) u z) =
      motion N b P H u z := by
  rw [moved,map_read (hH z),position,motion,offset,Int.natCast_floor_eq_floor
    (mul_nonneg hu (Nat.cast_nonneg _))]

variable {E J : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [Fintype J]
    [BorelSpace E] [SecondCountableTopology E]

theorem from_motions (ht : Current.BoundedTwist) (hd : 0 ≤ d)
    (hn : Tendsto N l atTop) (hc : 0 < C)
    (ha : Tendsto a m (𝓝 0)) (hp : ∀ᶠ e in m, 0 < a e)
    (hY : ∀ᶠ e in m, Exclusion.Detection.Positive.Window l N (Y e) (a e) d C)
    (hy : Delete.Exterior.Represents l m (translated q N a d Y) d P)
    (hx : Near (limits l m) (fun z => N z.2.2) P d)
    (hb : b ≠ q)
    (hD : ∀ᶠ z in m.curry l, (D z).Finite ∧ ∀ x ∈ D z, -M*N z.2 ≤ (x b : ℝ))
    (hw : ∀ᶠ y : ℝ in atTop, ∀ U : Ultrafilter (κ × ι), (U : Filter _) ≤ m.curry l →
      ∀ H : κ × ι → Reading, (∀ z, Valid (H z)) → (∀ z, DependsOn (H z) (D z)) →
      ∀ x ∈ Set.Ici (0:ℝ), Around E J (U : Filter _) (motion N b (fun z => P (y,z)) H) x) :
    ∀ᶠ y : ℝ in atTop,
      Dominates (m.curry l) D (fun _ => vacuum)
        (fun z => (fieldMeasure (P (y,z))).toMeasure) := by
  filter_upwards [off_patch ht hd hn hc ha hp hY hy hx hb hD,hw] with y h₁ h₂
  refine h₁ fun U hU H hH he => ?_
  obtain ⟨f,hf,hf'⟩ := along (h₂ U hU H hH he)
  exact ⟨f,hf,fun u hu => (hf' u hu).congr fun z => (motion_eq hH hu _ _ _ z).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
end
