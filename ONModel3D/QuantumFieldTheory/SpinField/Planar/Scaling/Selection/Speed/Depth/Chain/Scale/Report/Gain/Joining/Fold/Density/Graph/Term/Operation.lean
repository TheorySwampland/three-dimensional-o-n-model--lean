module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Mask

/-! At one signed period a pullback is literal substitution, and multiplication by an untimed symbol uses its original value. The scale factor is independent of the auxiliary color. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Network MeasureTheory
open Network.Flow (Frame Wide Hulled Sphere Tuning Weight)
open Flow.Room (tag)
open scoped Classical

variable {κ : Type} {F : Frame κ} {p : Hulled} {α : Wide}

open Fold.Time (Timed Placed)
variable {P Q : Type} [MeasurableSpace P] [MeasurableSpace Q]
    {o : F.Tables} {τ : ℝ} {a : P → ℝ} {S : F.Quantity o P}

def cost (F : Frame κ) (α : Wide) (d c : Weight P) (m : P → ℝ) (p : P) :=
  Weight.trim d c m F.bound p * (d.level α p / c.level α p)

theorem scale_apply (h : Timed F τ a S) (c : Weight P) (m : P → ℝ) (hm : Measurable m)
    (T : F.Tables) (α : Wide) (j : ℤ) (p : P) :
    (h.scale c m hm).map T (α,j,p) =
      cost F α S.weight c m p * h.map T (α,j,p) := rfl

theorem pull_apply (h : Timed F τ a S) (f : Q → P) (hf : Measurable f)
    (T : F.Tables) (α : Wide) (j : ℤ) (p : Q) :
    (h.pull f hf).map T (α,j,p) = h.map T (α,j,f p) := one_mul _

theorem symbol_apply (S : F.Quantity o P) (f : Q → P) (hf : Measurable f)
    (T : F.Tables) (α : Wide) (p : Q) :
    (S.pull f hf).map T (α,p) = S.map T (α,f p) := one_mul _

theorem read_apply (f : P → Flow.Family) (hf : Measurable f)
    (T : F.Tables) (α : Wide) (p : P) :
    (F.read o f hf).map T (α,p) =
      (Flow.load F.ratio.val F.cost α.val (f p))⁻¹ *
        Flow.value F.cost F.period_pos T α.width (f p) := by
  unfold Frame.read Flow.Symbol.diagram
  rw [Flow.Site.read_apply]
  rfl

theorem mul_apply (h : Timed F τ a S) (Y : F.Quantity o P)
    (T : F.Tables) (α : Wide) (j : ℤ) (p : P) :
    (h.mul Y).map T (α,j,p) = h.map T (α,j,p) * Y.map T (α,p) := by
  rw [Timed.mul,Flow.times_apply,Time.repeat_apply]

theorem weigh_apply (h : Timed F τ a S) (Y : F.Quantity o P) (hY : Y.weight = Weight.one)
    (T : F.Tables) (α : Wide) (j : ℤ) (p : P) :
    (h.weigh Y hY).map T (α,j,p) = h.map T (α,j,p) * Y.map T (α,p) :=
  mul_apply h Y T α j p

theorem added_apply {I : Type} [Fintype I] {S : I → F.Quantity o P} {c : Weight P}
    {hc : ∀ i, (S i).weight = c} (h : ∀ i, Timed F τ a (S i))
    (T : F.Tables) (α : Wide) (j : ℤ) (p : P) :
    (Timed.added (hc := hc) h).map T (α,j,p) = ∑ i, (h i).map T (α,j,p) :=
  map_sum (Table.eval (α,j,p)) _ _

variable {r : ℕ}
    {E₀ E : F.Quantity o (Frame.Place r)} {K : F.Quantity o (Pair F)}

def read (F : Frame κ) (T : F.Tables) (α : Wide) (w : Flow.Family) :=
  (Flow.load F.ratio.val F.cost α.val w)⁻¹ * Flow.value F.cost F.period_pos T α.width w

def place (p : Hulled) (k : Fin r) := (p.1,p.2,k)

def row (h : Placed τ E) (T : F.Tables) (α : Wide) (j : ℤ) (k : Fin r) (p : Hulled) :=
  h.map T (α,j,place p k)

theorem opening_none (h₀ : Placed τ E₀) (h : Placed τ E) (hK : K.weight = Weight.one)
    (he₀ : E₀.weight = F.placed r) (T : F.Tables) (α : Wide) (j : ℤ) (k : Fin r) (p : Hulled) :
    row (Time.opening h₀ h hK none) T α j k p =
      factor F α none p * row h₀ T α j k p := by
  rw [row,Time.opening,scale_apply,he₀]
  rfl

theorem opening_drop (h₀ : Placed τ E₀) (h : Placed τ E) (hK : K.weight = Weight.one)
    (he : E.weight = F.placed r) (T : F.Tables) (α : Wide) (j : ℤ) (k : Fin r) (p : Hulled) :
    row (Time.opening h₀ h hK (some none)) T α j k p =
      factor F α (some none) p * row h T α j k (dropped F p) := by
  rw [row,Time.opening,scale_apply,pull_apply]
  change cost F α (E.weight.pull F.dropped F.measurable_dropped) _ _ _ * _ = _
  rw [he]
  rfl

theorem opening_pair (h₀ : Placed τ E₀) (h : Placed τ E) (hK : K.weight = Weight.one)
    (he : E.weight = F.placed r) (T : F.Tables) (α : Wide) (j : ℤ) (k : Fin r) (p : Hulled)
    (q : Pair F) (b : Bool) :
    row (Time.opening h₀ h hK (some (some (q,b)))) T α j k p =
      factor F α (some (some (q,b))) p *
        (row h T α j k (separate F q b p) * read F T α (opposite F q b p) * K.map T (α,q)) := by
  rw [row,Time.opening,scale_apply,weigh_apply,mul_apply,pull_apply,read_apply,symbol_apply]
  let w := (F.read o (F.closed (detached q b) (!b) (r := r)) (F.measurable_closed _ _)).weight
  change cost F α ((E.weight.pull (fun p => (F.closed (retained q b) b p,p.2))
    ((F.measurable_closed _ _).prodMk measurable_snd)).mul w) _ _ _ * _ = _
  rw [he]
  cases b <;> rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
