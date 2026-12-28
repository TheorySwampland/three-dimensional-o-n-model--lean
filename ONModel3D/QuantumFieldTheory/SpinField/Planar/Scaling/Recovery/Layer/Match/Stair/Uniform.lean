module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Read
import Mathlib.Tactic.Linarith

/-! The same amplitude also controls the whole lattice. It can
therefore be used to keep the marker near the target for the next
step and to pass every local free test at this step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair

open MeasureTheory StatisticalMechanics Critical Filter
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Scaling.Equator.Window.Prediction (move_inside gap_self)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Band.Tree (combine one grouped width_combine)
open Letter (Sensor)
open UniqueCFT.Report (Law)
open Draw (Stable variation)
local notation "Ω" => SpinConfiguration 2

def Region (π : State) (o : Site) (l : ℕ) (i : Site) : Prop :=
  FreeExterior π (move (center o l i) (box (17*width l)))

variable {π ν : State} {o i : Site} {m l : ℕ} {α C K A B e : ℝ}

theorem Region.inside (h : Region π o l i) :
    FreeExterior π (move (center o l i) (box l)) :=
  FreeExterior.mono h (Finset.map_subset_map.mpr (Cut.box_subset (by unfold width; omega)))

theorem Region.coarse (h : Region π o (combine m l) i) :
    FreeExterior π (move (center o (combine m l) i) (box (3*width m*l))) := by
  refine FreeExterior.mono h (move_inside ?_)
  rw [gap_self,zero_add,width_combine,mul_assoc,mul_comm (width m) l]
  have hh := Nat.mul_le_mul_right (width m) (show l ≤ width l by unfold width; omega)
  omega

def Uniform (ν : State) (ψ : RealTest) (e freq δ lo hi : ℝ) : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] {T : (I → ℝ) → Law E}
    {L : ℝ}, Stable T L →
  ∀ W S η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop,
    ∀ {l : ℕ} {o : Site} {D : Type} [Fintype D] {P : Sensor D o l}
      {H : Fin 2 → D → ℝ} {F : Fin 2 → Ω → ℝ},
    1 ≤ l → Marked ν ψ e freq δ P H F →
    ∃ c ∈ Set.Icc lo hi, ∀ {z : ℝ} {w : I → Site → ℝ} {j : I → Fin 2}
      {Q : Sensor E o (combine m l)} {π : State} {i : Site},
      |multiplier ν m l z| ≤ S →
      (∀ d, ∀ k ∈ box m, |w d k| ≤ W/(width m:ℝ)^3) →
      Region π o (combine m l) i →
      (∫ σ, variation (T (Draw.predicted o l m (flat ν l) z w j c i σ))
        (Q.read σ i) ∂π.toMeasure) ≤ η/2 →
      (∫ σ, (one P m (Draw.step m H z w j T)).output.distance Q i σ ∂π.toMeasure) ≤ η

theorem uniform (r : Rates ν K A B) (g : Growth ν α C) (ht : Current.BoundedTwist)
    {ψ : RealTest} (hp : 0 < ψ 0) (hn : ∀ p, 0 ≤ ψ p) (he : 0 < e) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
    ∃ δ lo hi : ℝ, 0 < δ ∧ 0 < lo ∧ lo ≤ hi ∧ Uniform ν ψ e t δ lo hi := by
  obtain ⟨a,V,ha,hp'⟩ := profiles g hp hn
  obtain ⟨t₀,h₀,hc⟩ := Draw.sampled r g ht ha V he
  refine ⟨t₀,h₀,?_⟩
  intro t ht₀ ht₁
  obtain ⟨δ,lo,hi,hδ,hlo,hhi,h⟩ := hc t ht₀ ht₁
  refine ⟨δ,lo,hi,hδ,hlo,hhi,?_⟩
  intro I E _ _ T L hT W S η hη
  obtain ⟨ξ,hξ,hq⟩ := Draw.precision I hT.nonneg hη
  filter_upwards [h W (allowance C S) ξ (allowance_nonneg ..) hξ] with m hm
  intro l o D _ P H F hl hP
  obtain ⟨hu,hv⟩ := hp' l hl
  obtain ⟨c,hc,hm'⟩ := hm hl hu hv hP.symmetry hP.marker hP.near
  refine ⟨c,hc,?_⟩
  intro z w j Q π i hz hw hπ hf
  let Y := Draw.predicted o l m (flat ν l) z w j c i
  have hy : Continuous Y := Draw.continuous_predicted ..
  refine (hT.transfer (P := grouped P m) (Y := Y) (X := Draw.signals m H z w j)
    (fun d => ((continuous_apply d).comp hy).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (hT.integrable π Q i hy) hf (fun _ => le_rfl)
    (fun d => hm' (multiplier_bound g hl hz) hπ.coarse (hw d) (j d))).trans ?_
  linarith only [hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair
end
