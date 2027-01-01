module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Split

/-! Compare the responses of a shifted test and the original test
after conditioning on their respective panels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate

open Finset UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract group le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update
open Actual.Update.Ring
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A U Z : Type} {m N n s l r a d k : ℕ} {u v : Site}
    {h : τ u (box s) ⊆ box N}
    {b : Word A m × U → Z} {P : Precision}
    {H : Layers A} {R : Finset (Fin (d+1))}

open Reference
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table)
open Real (exp)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {T : Route A (Word A m)} {J : Word A m → Law U} {β : U → A}
    {G : Book (Word A m) U} {δ D c C ρ : ℝ}
    (t : Track A T J β G) (ht : T.kernel = Meet.Terminal.rule hc 0)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

omit [Nonempty A] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem cut_crop (hh : Homogeneous q) (h : τ u (box s) ⊆ box N)
    {F : Word A (combine s m) → ℝ} {g : Word (Word A m × U) s → ℝ}
    (hF : Fibre.Cut P (record hq J s) k (F ∘ Fibre.fine) g) :
    Fibre.Cut P (record hq J N) k
      ((F ∘ crop (block_place h m)) ∘ Fibre.fine) (g ∘ crop h) := by
  refine ⟨fun x => hF.uniform _,?_⟩
  have he := ((history_crop hq hh h J).moment _).mpr hF.error
  simpa only [record,Function.comp_def,fine_crop] using he

include t ht in
theorem compare (hh : Homogeneous q) (hp : K.push q = z)
    (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*Fibre.order d k) δ D H)
    (he : exp (-(δ*r)) ≤ P.E)
    (h : τ u (box s) ⊆ box (2*s)) (hu : u ∈ box l) (hl : 4*l ≤ r)
    (hr : 16 ≤ r) (hs : cover d r ≤ s)
    (hN : Within P (combine (2*s) m)) (hc₀ : Fibre.Budget P d)
    (h₁ : Shields P (β ∘ Prod.snd) (record hq J (2*s)) d k r l)
    (h₂ : Shields P (β ∘ Prod.snd) (record hq J s) d k r l)
    {F : Word A (combine s m) → ℝ} {g : Word (Word A m × U) s → ℝ}
    (hF : Fibre.Cut P (record hq J s) (Fibre.order d k) (F ∘ Fibre.fine) g)
    (hg : ReadsOn (fun i : ↥(box s) => i.val ∈ box r) g) :
    Moment (table z hz (box (2*s))) k (P.err (Fibre.exponent d+5))
      (fun x => vary hc hq (2*s) d (fun _ => H) (F ∘ crop (block_place h m)) x -
        vary hc hq s d (fun _ => H) F (crop h x)) := by
  have h₀ := radius_le r d
  unfold cover at hs
  have h₃ := le_combine s m
  have h₄ := le_combine (2*s) m
  have hF₀ := cut_panel hq J hh (Fibre.order_pos d hk) hd hD hf he
    (by omega : r ≤ combine (2*s) m/16) hN d
  rw [← sheet_empty u P H r d] at hF₀
  have hG₀ := cut_panel hq J hh (Fibre.order_pos d hk) hd hD hf he
    (by omega : r ≤ combine s m/16) (hN.lower (combine_mono m (by omega))) d
  have hw := hc₀.compare hk (history_crop hq hh h J) (terminal_crop (β ∘ Prod.snd) h)
    (sheet_degree u P H r m (2*s) d U) (degree P H r m s d U) hF₀ hG₀
    (cut_crop hq hh h hF) hF (split H h hu hl hr hs hN h₁ h₂ hg)
  have hi := t.image (blockTable q hq m (2*s))
  rw [block_output ht hq hz hp] at hi
  rw [← hi.moment]
  refine hw.dom fun x => le_of_eq (congrArg abs ?_)
  exact congrArg₂ (· - ·) (read_fibre t ht hq H d (F ∘ crop (block_place h m)) x).symm
    (read_fibre t ht hq H d F (crop h x)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate
end
