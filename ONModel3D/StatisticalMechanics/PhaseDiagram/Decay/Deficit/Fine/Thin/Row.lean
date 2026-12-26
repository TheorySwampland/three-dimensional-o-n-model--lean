module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin.Reading
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Moment

/-! Identification of the one-slot Appell prediction with the signed one-site reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin

open Finset MeasureTheory Cumulant
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p a : ℤ} {x z o : Site} {q t k l d n w R s : ℕ} {β ρ b B m : ℝ}
  {Z F : SpinConfiguration N → ℝ} {H : Site → Site → ℝ} {γ : Site → ℝ}

open Mirror.Small (prediction)

def table (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (p : ℤ) (o : Site) (d : ℕ) (H : Site → Site → ℝ) :=
  prediction i j ν R p (atSite o) (fun _ : Fin 1 => d) (fun _ => H)

theorem at_zero (y : Fin 1 → Site) : atSite (y 0) = y :=
  funext fun _ => congrArg y (Subsingleton.elim _ _)

theorem rows_eq (y : Fin 1 → Site) (f : (Fin 1 → Site) → ℝ) :
    rows (atSite o) (fun _ => d) (fun _ => H) f y =
      ∑ a ∈ cell o d (y 0), H (y 0) a * f (atSite a) := by
  rw [← at_zero y]
  refine sum_bij' (fun x _ => x 0) (fun a _ => atSite a)
    (fun _ hx => Fintype.mem_piFinset.mp hx 0)
    (fun _ ha => Fintype.mem_piFinset.mpr fun _ => ha) (fun x _ => at_zero x)
    (fun _ _ => rfl) (fun x _ => ?_)
  rw [at_zero x]
  simp [atSite]

theorem given_row (h : Threshold.BoundaryState β ν) (hq : 2 ≤ q)
    (hb : 0 < B) (h₁ : Basic i j ν R w q B) (h₂ : Basic i j ν R w (2*q) B)
    {y : Fin 1 → Site} (hx : p + w ≤ y 0 0) (ht : 1 ≤ t) (hk : t+1 ≤ k)
    (hh : High o d k b H) (hd : 8*d ≤ w) :
    root ν.toMeasure q (table i j ν R p o d H y) ≤
      (1+b) * (costAt q t * B) * ((d:ℝ)/w)^t := by
  obtain ⟨Z,⟨hz,hm⟩,he⟩ := Past.select_row i j ν R p (atSite o) (fun _ => d)
    (fun _ => H) hq y
  rw [rows_eq] at he
  exact he.trans_le ((le_abs_self _).trans (row h hz hm hb h₁ h₂ hx ht hk hh hd))

theorem front_card (p : ℤ) (hw : w ≤ R) (hr : 1 ≤ R) :
    (#(Fintype.piFinset fun _ : Fin 1 => front₀ p w (2*w) R):ℝ) ≤ 125*(R:ℝ)^3 := by
  let v : Site := ![p,0,0]
  have he : (front₀ p w (2*w) R).image (· - v) ⊆ Table.Smooth.box (2*R) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_front₀.mp hx
    refine Model.mem_box.mpr fun c => ?_
    fin_cases c <;> simp [v] <;> first | omega | (rw [abs_le]; omega)
  have hc := card_le_card he
  rw [Model.card_cube,card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)] at hc
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,pow_one]
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  rw [show (125:ℝ) = 5^3 by norm_num,← mul_pow]
  have hr' : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  gcongr; linarith

theorem mem (hq : 2 ≤ q) {y : Fin 1 → Site} :
    MemLp (table i j ν R p o d H y) q ν.toMeasure := by
  unfold table prediction rows
  refine memLp_finsetSum _ fun x _ => MemLp.const_mul ?_ _
  exact MemLp.condExp (by exact_mod_cast (show 1 ≤ q by omega))
    ((Mirror.appell_continuous x).memLp_of_hasCompactSupport (.of_compactSpace _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin
end
