module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Ready.Phase

/-! Choose the first depth, the uniform inverse bound and the
per-phase price before the stationary input. Then intersect a finite
set of neighbourhoods after choosing the parent width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Ready

open Network Network.Flow Finset Function Filter
open Slot (Room scale Mass)
open Letter.Period.Magnetic.Report (Replacement tile)
open Acceleration Acceleration.Menu
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Eliminate (low)
open scoped Classical Topology

variable {κ A : Type} [Fintype A] [Fintype κ]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {Q : FieldLaw 2}
    {u t r d σ Δ p K J : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η : Wide}
    (X : High.Supply κ Q Δ p d u η) {β : ℕ}

local notation "E" => Mass X.F u
local notation "Z" => Table.Map X.F.Tone × (A → E)
local notation "B" => X.F.ratio.val

theorem uniform (hβ : X.F.period = width β) (b : Local.Reserve B r t)
    {R : Replacement X.F u Δ σ}
    (hl : ∀ c, R.leg c R.base = X.F.ends.unit.val^(-Δ) • Slot.point η (X.h.centerLeg X.c c))
    (mark : Fin 2 → A → ℝ) (ε H : ℝ) :
    ∃ (w j n l : ℕ), ∃ K ≥ (1:ℝ), ∃ D : ℕ → ℝ, ∀ N ≥ b.cut,
    ∀ (Y : A → E) (hY : Bounded R mark ε H Y), ∀ᶠ x : Z in 𝓝 (R.base,Y),
      ∀ a, l ≤ a → a ≤ N-b.cut →
        Phase X (level X β N) w j n a r t K (D a) (constant X hY) x := by
  have hb : 6 ≤ B := by nlinarith only [X.h.fit.protect,X.h.fit.ratio]
  have hw : (scale X.F 1).val ≤ 1/6 := by
    rw [Slot.scale_val,pow_one,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  obtain ⟨j,n,hj⟩ := exists_size X.h.fit (scale X.F 1).property hw
  obtain ⟨K,hK,D,l,_,h⟩ := Local.physical X hβ (Column.sharpen X.h hj) hl mark ε H
  have hf := eventually_all.mpr fun i => hj.fits X.h.lower X.h.upper
    (M := fun a => level X β (a-1)) ((level_limit X hβ).comp (tendsto_sub_atTop_nat 1))
    (X.h.fit.inner i) (X.h.fit.low i)
  obtain ⟨l₀,hl₀⟩ := eventually_atTop.1 hf
  refine ⟨1,j,n+1,max l l₀,K,hK,D,fun N hN Y hY => ?_⟩
  have hh (a : Fin (N+1)) : ∀ᶠ x : Z in 𝓝 (R.base,Y), max l l₀ ≤ a.val → a.val ≤ N-b.cut →
      Phase X (level X β N) 1 j (n+1) a.val r t K (D a.val) (constant X hY) x := by
    by_cases ha : max l l₀ ≤ a.val
    · obtain ⟨hw,hn,hg,hv⟩ := h a.val (le_of_max_le_left ha)
      have hq := level_eq X hβ (Nat.sub_pos_of_lt hw)
      filter_upwards [hv Y hY] with x hx _ ha'
      exact ⟨hn,_,⟨X.large,hw.le,hq⟩,b.width_le hN ((Nat.sub_le _ _).trans ha')
        (level_eq X hβ (b.pos.trans_le hN)) hq,
        fun i => ⟨hg i,Column.open_slot X.h (hl₀ _ (le_of_max_le_right ha) i) (hg i)⟩,hx⟩
    exact .of_forall fun _ hx => (ha hx).elim
  filter_upwards [eventually_all.mpr hh] with x hx a ha ha'
  exact hx ⟨a,by omega⟩ ha ha'

theorem bands (hβ : X.F.period = width β) (b : Local.Reserve B r t)
    {N : ℕ} (hN : b.cut ≤ N) :
    ∃ y : Bands X.F (level X β N) (N-b.cut) N u,
      y.fraction + u ≤ 1 ∧ r + (tile X.F (level X β N) (N-b.cut)).val ≤ t := by
  have hu := X.h.lower
  have hu' := X.h.upper
  have hb : 12 ≤ B := by nlinarith only [X.h.fit.protect,X.h.fit.ratio]
  have he : 1+u ≤ 1/2*(B*u) := by nlinarith only [hu,hu',hb]
  let y : Bands X.F (level X β N) (N-b.cut) N u :=
    ⟨X.large,b.terminal hN,level_eq X hβ (b.pos.trans_le hN),1/2,by norm_num,by norm_num,he⟩
  exact ⟨y,by change 1/2 + u ≤ (1:ℝ); linarith,by rw [reserve y]; exact b.margin hN le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Ready
end
