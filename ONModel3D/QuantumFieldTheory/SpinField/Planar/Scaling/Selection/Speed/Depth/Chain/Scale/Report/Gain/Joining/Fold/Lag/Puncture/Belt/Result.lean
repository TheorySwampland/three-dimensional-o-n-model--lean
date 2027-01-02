module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Belt.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Site
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass from the measured near and far estimates to one simultaneous middle sum on every retained word. The cutoff is fixed before the observation depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt

open Critical Finset WordJet Reference Real Filter Network
open Contact (Words)
open Magnetic.Word.Geometry (Ready)
open Network.Flow.Mark (Book)
open Meet (depth window PositiveScale)
open Density.Transfer (extent)
open Survey (Index)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology Classical

variable {κ A X : Type} [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {b : Book κ} {ε : ℝ}
    {l : Filter ℕ} {w : ℕ → ℝ} {σ : ℝ}
    {b₀ m g n₀ b₁ : ℕ} {R ρ : Spacing}
    {K : Channel (width m) A} {Y : ℕ → Signal.Mark → ℕ × Finset Site}
    {mark : Fin 2 → A → ℝ}
    {U : ℤ → Expansion ℕ A X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}

local notation "T" => fun j => Survey.panel K (Y j) mark

def middle (w : ℕ → ℝ) (U : ℤ → Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (K : Channel (width m) A) (Y : ℕ → Signal.Mark → ℕ × Finset Site)
    (mark : Fin 2 → A → ℝ) (b : Book κ) (σ : ℝ) (s j : ℕ)
    (t : F.Tone) (x y : X) (u : Words t) :=
  retained K (Y j) mark U s j (V s j) x y (Contact.marks b t j u)
    (exp (-σ*window w s)) (outer F j σ (window w s))

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 6144 in
theorem reduce (hw : PositiveScale l w) (h : log F.period < b₀)
    (ha : TreeJet.Adjust.Geometry F b m g n₀ b₁ R ρ ε) (hi : Meet.Mixing.Interior K)
    (hnear : Near l w U V K Y mark F b ε) (hfar : Far l w U V K Y mark F b ε)
    (k B L M : ℕ) :
    ∀ᶠ σ : ℝ in atTop, ∀ᶠ D in atTop, ∀ᶠ s in l,
      let j := depth w D s
      ∀ n, extent b₀ j ≤ n → n ≤ extent L j →
      ∀ t, F.size t ≤ B*window w s → ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ∀ u, Ready ε t j u →
        testNorm k 1 ((∑ c ∈ box n, Density.Graph.source U V T b s j t x y c u) -
          middle w U V K Y mark b σ s j t x y u) ≤ w s^M := by
  have hε := (mul_nonneg zero_le_two ρ.property.le).trans ha.spread
  have hg : 0 < g := lt_of_lt_of_le (by decide) ha.index
  have hh := mul_le_mul_of_nonneg_left ha.spread (Nat.cast_nonneg (α := ℝ) g)
  obtain ⟨C,hC,hist⟩ := Expense.record b ha.width_eq hi ha.short hε hg
    (by linarith only [hh,ha.gap] : 16 ≤ (g:ℝ)*ε)
  obtain ⟨α,hα,E,_,hu⟩ := hnear k B (L+1) (3*(L+1)+1)
  obtain ⟨β,hβ,E',_,hv⟩ := hfar k B (L+1) (3*(L+1)+1)
  have ht : Tendsto (fun σ : ℝ => σ-E') atTop atTop := by
    refine tendsto_atTop.2 fun c => ?_
    filter_upwards [eventually_ge_atTop (c+E')] with σ hσ
    exact le_sub_iff_add_le.mpr hσ
  filter_upwards [hu,ht.eventually hv,eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop ((E+((M:ℝ)+3))/α),
    ht.eventually_ge_atTop ((E'+((M:ℝ)+3))/β)] with σ h₁ h₂ hσ hs₁ hs₂
  filter_upwards [h₁,h₂,Lag.Puncture.Belt.late (ε := ε) hw ha.short h hσ g B,
    Meet.Weight.valid hC hw B,eventually_ge_atTop (1:ℕ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((M:ℝ)+3)]
    with D h₁ h₂ h₃ h₄ hD hd
  filter_upwards [h₁,h₂,h₃,h₄,hw.large,afford hw M (L+1) D,
    (Whitney.Read.depth_top hw hD).eventually_ge_atTop 1]
    with s hu hv hr hstart hW hpay hj j n hn hn' t ht' x y hx hy u hready
  have hpos := zero_le_one.trans hW
  have hrec := hist t j (hstart _ ht') u hready
  obtain ⟨hgδ,hδ,hc,hbox,hone,hmin⟩ := hr
  have hp := place_ready ha.short hready hrec hgδ (exp_pos _).le hδ hc
  have htop : ⌊outer F j σ (window w s)⌋₊ ≤ n := Nat.cast_le (α := ℝ) |>.mp
    ((Nat.floor_le (zero_le_one.trans hone)).trans (hbox.trans (Nat.cast_le.mpr hn)))
  have hbot := (mul_le_mul_of_nonneg_right hd hpos).trans (Meet.lower_depth w D s)
  have hq := hmin t ht' u hready
  have hm (i : Index (Contact.marks b t j u)) := hq i
    ((Nat.mul_pos (width_pos m) (Nat.mul_pos hrec.positive hrec.parcel.gaps.2.1)).trans_le
      (hrec.parcel.gaps.2.2.2 i).1)
  rw [shift F j σ (window w s) E'] at hp htop hone
  unfold middle
  rw [shift F j σ (window w s) E']
  have := F.period_pos
  exact (estimate K (Y j) mark U s j (V s j) x y hp htop hrec.parcel.count
    (extent_bound hj hn') hbot hpos (by positivity) hone hα hβ
    ((div_le_iff₀ hα).mp hs₁) ((div_le_iff₀ hβ).mp hs₂) hm
    (hu t ht' x y hx hy u hready) (hv t ht' x y hx hy u hready)).trans hpay

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt
end
