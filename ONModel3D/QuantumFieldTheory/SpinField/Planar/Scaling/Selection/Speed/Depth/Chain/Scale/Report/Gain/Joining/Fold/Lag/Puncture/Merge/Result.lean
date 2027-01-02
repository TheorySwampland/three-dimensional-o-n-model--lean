module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Joined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Merge.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Ready
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the gain before the aperture and the word cost before the comparison depth. The unclipped expression on the original graph is recovered from the two common measured determinants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge

open Critical Finset Filter Reference PowerSeries WordJet TreeJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open Survey (Index shell thickness)
open Meet (window depth PositiveScale)
open Network.Flow.Mark (Book)
open Recovery.Letter (Word)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype κ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g : ℕ} {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction}
    {mark : Fin 2 → A → ℝ} {F : Flow.Frame κ} {b : Book κ}
    {l : Filter ℕ} {T : ℕ → ℕ} {w J : ℕ → ℝ}
    {hb : ∀ s n, Baseline U s n} {hk : Meet.Mixing.Interior K} {ε H B : ℝ}

set_option maxHeartbeats 3800000
set_option maxRecDepth 6144

theorem result (hw : PositiveScale l w) (hroom : Meet.Weight.Room l w J T)
    (hτ : b.unit.val ≤ 1) (hε : 0 < ε)
    (hH : 3 ≤ H) (hB : 1 ≤ B)
    (hready : Density.Paired.Ready l w hk mark hb F b g ε H B)
    (hprep : Prepared l w U V K g mark F b ε hb)
    (href : Axial.References l T K mark U V hb)
    {T' : ℕ → ℕ} (hsmall : ∀ D : ℕ, ∀ᶠ s in l, depth w D s ≤ T' s)
    (hp : Predicted l T' K g mark U V hb) :
    Near l w U V K (fun j => shell m g (thickness 4 j)) mark F b ε := by
  intro k b₀ L M
  obtain ⟨α,hα,N,hN,hpredict⟩ := hp k
  obtain ⟨E,hE,hlen⟩ := lengths hw F hε hB b₀
  refine ⟨α,hα.1,E,hE,?_⟩
  let C := max (16:ℝ) g
  have hC : 16 ≤ C := le_max_left ..
  have hc : 1 ≤ C := le_trans (by norm_num) hC
  have hg : (g:ℝ) ≤ C := le_max_right ..
  let δ := Real.log F.period/2
  have hδ : 0 < δ := half_pos (Real.log_pos F.period_gt)
  let P₀ := 4*N+10
  filter_upwards [eventually_gt_atTop (0:ℝ)] with σ hσ
  filter_upwards [hready b₀,hprep b₀,ruler (F := F) (ε := ε) hw hτ b₀,
    eventually_ge_atTop 1] with D hready₀ hprep₀ hruler hD
  let θ := (D:ℝ)⁻¹
  have hθ : θ ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨inv_pos.mpr (zero_lt_one.trans_le (Nat.one_le_cast.mpr hD)),
      inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hD)⟩
  obtain ⟨τ,hτ₀,hh⟩ := hpredict N le_rfl 1 le_rfl P₀ le_rfl θ hθ.1 θ hθ.1 C hC δ hδ L
  obtain ⟨G₀,hG₀,D₀,hD₀,hout⟩ := hh τ ⟨hτ₀,le_rfl⟩
  let G := max H G₀
  have hG : H ≤ G := le_max_left ..
  obtain ⟨P,hP⟩ := exists_nat_ge (Density.Paired.total B G + E + M + 1)
  have hdemand : 0 ≤ Density.Paired.demand B G P := by
    unfold Density.Paired.demand
    linarith only [hH,hG,hB,Nat.cast_nonneg (α := ℝ) P]
  obtain ⟨d₀,hax⟩ := href k 1 P τ hτ₀
  have htop := Whitney.Read.depth_top hw hD
  have hlate : Tendsto (fun s => (s,depth w D s)) l (late l T) :=
    tendsto_inf.mpr ⟨tendsto_id.prodMk htop,tendsto_principal.mpr (hroom.interior D)⟩
  have hlower : Tendsto (fun s => (s,depth w D s)) l (late l T') :=
    tendsto_inf.mpr ⟨tendsto_id.prodMk htop,tendsto_principal.mpr (hsmall D)⟩
  have hplace := placement (K := K) (c := 1) (P := P₀)
    (show 1 ≤ N by omega) le_rfl le_rfl hδ hc hg (le_trans (by norm_num) hD₀)
  filter_upwards [hw.large,htop.eventually_ge_atTop 6,htop.eventually_ge_atTop d₀,
    htop.eventually hplace,offset hw hσ g (256*C*D₀),hruler,hlen D hD,
    hready₀ 1 le_rfl N k P θ hθ G hG,hprep₀ k 1 P τ hτ₀,
    hlate.eventually hax,hlower.eventually (hout _ hdemand)]
    with s hlarge hj hd₀ hgrid hoff hr hlen₀ h₁ h₂ h₃ h₄
  intro j t ht x y hx hy u hu p T₀ i d v hv hv'
  obtain ⟨hin,hw₀,hs⟩ := h₁ t ht x hx u hu
  have hlow : d₀ ≤ d := (show d₀ ≤ j from hd₀).trans
    ((le_self_pow₀ (by omega : 1 ≤ j) (by decide : 2 ≠ 0)).trans (smaller hw₀ i).le)
  have hd : 0 < d := (Nat.zero_le _).trans_lt (smaller hw₀ i)
  have hexp := hr t ht u hu i hd
  obtain ⟨hsmall,hsep⟩ := hoff.2 d v hv'
  obtain ⟨hstart,hl,hupper,hclose,hl₀,hin₀,hout₀,houter⟩ := hgrid p hw₀ i hexp v hsep
  have ht₀ := covered hw₀ (c := 1) le_rfl
  have hbox := room hw₀ (c := 1) le_rfl i hsmall
  have hz : (p.get i).1 ∈ Relay.Layout.domain m (1*j) :=
    ht₀ (Survey.included K _ p i (by simp [Survey.support]))
  have hmat := h₂ t ht x y hx hy u hu ht₀ hbox.target.2 i (close hw₀ i hoff.1 hv')
  have href' := h₃ x hx y hy _ p i hlow v ht₀ hbox
  have he := h₄ x y hx hy p hw₀ i v hv hexp hstart hl hupper hl₀ hin₀ hout₀ hz hbox.target.2
  have hwj : window w s ≤ j :=
    (le_mul_of_one_le_left (zero_le_one.trans hlarge) (Nat.one_le_cast.mpr hD)).trans
      (Meet.lower_depth w D s)
  have hp' (n : ℕ) (hn : n ≤ p.length) :=
    hlen₀ t ht u hu n (hn.trans_eq (Contact.marks_length u))
  exact joined hj (zero_le_one.trans hlarge) hwj hH hG (le_max_right ..)
    (zero_le_one.trans hE) hB hθ hP hp' hw₀ hout₀ hclose
    houter ht₀ hbox.target.2 hbox.plus hbox.minus hz
    hin hs hmat href' he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge
end
